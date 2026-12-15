-- Prove2me | Theorems.hex_b9.hex_e2.Thm_SpecBeyondKW_proposition_1_2
-- name    : SpecBeyondKW.proposition_1_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:45.009957+00:00
-- url     : https://prove2.me/theorems/b9e2d7e8-6ec3-5105-8c9d-b4405657bc4e
-- title:
--   Proposition 1.2 — ⟨w|ρ̂|w⟩ is (4⟨w|ρ|w⟩/n + 2d/n², 1/n)-sub-gamma
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. For any pure state $|w\rangle\in\mathbb C^d$, $\langle w|\hat\rho|w\rangle$ is $(v,c)$-sub-gamma with $v=\frac4n\langle w|\rho|w\rangle+\frac{2d}{n^2}$, $c=\frac1n$.
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: n copies → 0 < n; reason: Lemma 3.2 assumes n ≥ 1; the estimator divides by n
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Proposition 1.2, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Proposition 1.2** (a sub-gamma bound for `Mix(A_GPS)`), arXiv:2607.27117v1, p. 7. Let `ρ ∈ ℂ^{d×d}` be a mixed
state and `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`). For every pure state `|w⟩ ∈ ℂ^d`, the random variable `⟨w|ρ̂|w⟩` (real, as `ρ̂` is
Hermitian) is `(v, c)`-sub-gamma with `v = (4/n) ⟨w|ρ|w⟩ + 2d/n²`, `c = 1/n`. -/
theorem proposition_1_2 (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀)
    (w : Fin d → ℂ) (hw : IsUnitVec w) :
    IsSubGamma (mixJoint d r n ψ₀) (fun p => expect (mixEst n p.2) w)
      (4 / n * expect ρ w + 2 * d / (n : ℝ) ^ 2) (1 / n) := by sorry

end SpecBeyondKW
