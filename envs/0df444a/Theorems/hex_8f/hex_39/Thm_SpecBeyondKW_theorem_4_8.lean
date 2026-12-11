-- Prove2me | Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8
-- name    : SpecBeyondKW.theorem_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:49.613187+00:00
-- url     : https://prove2.me/theorems/8f390a03-a518-5045-bce7-bccbfaddbf9d
-- title:
--   Theorem 4.8 — relative error bound for Mix(A_GPS), C = 432
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. With probability at least $0.99$, for all pure states $|w\rangle$,
--   $$|\langle w|(\hat\rho-\rho)|w\rangle|\le C\sqrt{\tfrac dn\big(\langle w|\rho|w\rangle+\tfrac dn\big)},\qquad C=432.$$
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: n copies → 0 < n; reason: Lemma 3.2 assumes n ≥ 1; the estimator divides by n
--   - encoding: C a universal constant "which we can take to be at most 432" → C = 432; reason: the bound is monotone in C, so "some C ≤ 432 works" and "432 works" are equivalent
--   - encoding: "with probability at least 0.99, for all …" (one event) → the measure of the set of outcomes satisfying the conjunction for all … is ≥ ENNReal.ofReal 0.99; reason: Lean convention; the measure is applied to a set (outer measure if it is not measurable)
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Theorem 4.8, p. 30 (PDF 30)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Theorem 4.8** (a relative error bound; Theorem 1.3 restated), arXiv:2607.27117v1, p. 30. Let `ρ ∈ ℂ^{d×d}` be
a mixed state and `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`). With probability at least `0.99`, for all pure states `|w⟩`
simultaneously, `|⟨w|(ρ̂ − ρ)|w⟩| ≤ C √((d/n)(⟨w|ρ|w⟩ + d/n))` with `C = 432` (the paper: "C is a
universal constant, which we can take to be at most 432"; the proof sets `C = 6·C₁`, `C₁ = 72`).
The event is `RelErr 432 n ρ ρ̂`. -/
theorem theorem_4_8 (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | RelErr 432 n ρ (mixEst n p.2)} ≥ ENNReal.ofReal 0.99 := by sorry

end SpecBeyondKW
