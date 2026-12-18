-- Prove2me | Theorems.hex_76.hex_75.Thm_SpecBeyondKW_lemma_5_3
-- name    : SpecBeyondKW.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:50.569459+00:00
-- url     : https://prove2.me/theorems/7675e8fb-5df3-5b9c-a0b1-d63b126a8ab1
-- title:
--   Lemma 5.3 — bucketing guarantees: misclassification, large eigenvalues, alignment
-- statement:
--   There is a constant $C_2>0$ such that: given a threshold $0<B<1$ and $\varepsilon\in(0,1)$, if the $\mathrm{Mix}(\mathcal A_{GPS})$-based bucketing algorithm (Definition 5.2) is run on $n\ge C_2\,d/(B\varepsilon^2)$ copies of $\rho$, with outputs $\hat\alpha_{Large}=\mathrm{spec}(\hat\rho)_{\le r}$ and $\{\Pi,\bar\Pi\}$, $r=\mathrm{rank}(\Pi)$, then with probability at least $0.99$ simultaneously:
--   1. $\|\bar\Pi\rho\bar\Pi\|_\infty\le1.1B$;
--   2. $r\le1.1/B$ and $d_{TV}(\hat\alpha_{Large},\mathrm{spec}(\rho)_{\le r})\le\varepsilon$;
--   3. $d_{TV}(\mathrm{spec}(\Pi\rho\Pi+\bar\Pi\rho\bar\Pi),\mathrm{spec}(\rho))\le\varepsilon$.
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: "with probability at least 0.99, for all …" (one event) → the measure of the set of outcomes satisfying the conjunction for all … is ≥ ENNReal.ofReal 0.99; reason: Lean convention; the measure is applied to a set (outer measure if it is not measurable)
--   - encoding: "There exists some constant C₂ > 0 such that if n ≥ C₂ d/(Bε²)" → ∃ C₂ > 0 quantified before d, ρ, B, ε, n; reason: C₂ is an absolute constant
--   - encoding: ε ∈ (0,1), Section 5’s standing assumption (p. 36) → hypotheses 0 < ε < 1; reason: copied from the section preamble
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 5.3, p. 36 (PDF 36)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_ff.hex_bc.Def_SpecBeyondKW_Spectral

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 5.3** (bucketing algorithm guarantees), arXiv:2607.27117v1, p. 36. There is an absolute constant
`C₂ > 0` such that the following holds. Let `0 < B < 1`, `ε ∈ (0, 1)` (Section 5's standing
assumption, p. 36), `ρ ∈ ℂ^{d×d}` a mixed state, and run the `Mix(A_GPS)`-based bucketing
algorithm (Definition 5.2) on `n ≥ C₂ d/(Bε²)` copies of `ρ`: `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`). `Π` is the projector onto the
eigenvectors of `ρ̂` with eigenvalue `≥ B`, `Π̄ = I − Π`, `r' = rank(Π)` and
`α̂_Large = spec(ρ̂)_{≤r'}`. Then with probability at least `0.99`, simultaneously:
(1) `‖Π̄ρΠ̄‖_∞ ≤ 1.1B`; (2) `r' ≤ 1.1/B` and `d_TV(α̂_Large, spec(ρ)_{≤r'}) ≤ ε`;
(3) `d_TV(spec(ΠρΠ + Π̄ρΠ̄), spec(ρ)) ≤ ε`. -/
theorem lemma_5_3 :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (d r n : ℕ) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀)
      (B ε : ℝ), 0 < B → B < 1 → 0 < ε → ε < 1 → C₂ * d / (B * ε ^ 2) ≤ n →
      mixJoint d r n ψ₀ {p |
        opNorm ((1 - bucketProj (mixEst n p.2) B) * ρ * (1 - bucketProj (mixEst n p.2) B)) ≤
            1.1 * B ∧
          (((bucketProj (mixEst n p.2) B).rank : ℝ) ≤ 1.1 / B ∧
            dTVTop (bucketProj (mixEst n p.2) B).rank (spec (mixEst n p.2)) (spec ρ) ≤ ε) ∧
          dTV (spec (bucketProj (mixEst n p.2) B * ρ * bucketProj (mixEst n p.2) B +
              (1 - bucketProj (mixEst n p.2) B) * ρ * (1 - bucketProj (mixEst n p.2) B)))
            (spec ρ) ≤ ε} ≥ ENNReal.ofReal 0.99 := by sorry

end SpecBeyondKW
