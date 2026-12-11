-- Prove2me | Theorems.hex_4d.hex_ba.Thm_SpecBeyondKW_proposition_4_7
-- name    : SpecBeyondKW.proposition_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:35.723331+00:00
-- url     : https://prove2.me/theorems/4dbab87b-bf23-5e1d-8fab-1aee63f25fc5
-- title:
--   Proposition 4.7 — the Mix(A_GPS) plug-in estimator tr(Oρ̂) is sub-gamma
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a rank-$r$ mixed state and $\hat\rho$ the output of $\mathrm{Mix}(\mathcal A_{GPS})$ on $n$ copies of $\rho$. If $O$ is PSD with $\|O\|_\infty\le1$, then $X=\mathrm{tr}(O\hat\rho)$ is $(v,c)$-sub-gamma with $v=\frac{2r\,\mathrm{tr}(O^2)+4n\,\mathrm{tr}(O^2\rho)}{n^2}$, $c=\frac1n$. More generally, for any observable $O$ with $\|O\|_\infty\le1$, $X$ is $(2v,2c)$-sub-gamma. Here $r$ is the dimension of the purifying register (any $r$ with $\mathrm{rank}\rho\le r\le d$).
--
--   Differences from the source:
--   - generalization: ρ̂ the output of Mix(A_GPS) purifying a rank-r state into ℂ^d⊗ℂ^r with r = rank ρ (Figure 4; full-rank purification r = d in Sections 6.2–6.3) → every r with rank ρ ≤ r ≤ d and every fixed purification ψ₀ ∈ ℂ^d⊗ℂ^r of ρ; reason: the proofs only use r ≤ d (ρ̂ ⪰ −(r/n)I ⪰ −(d/n)I, v ≤ 2d…); r = rank ρ and r = d are special cases, and the law does not depend on the purification
--   - encoding: the output law of Mix(A_GPS) (random purification channel of the quoted Lemma 3.2, then Hayashi’s measurement) → mixJoint d r n ψ₀ (Haar U ∈ U(r) and Hayashi’s outcome v on n copies of (I⊗U)ψ₀), output mixEst n v; reason: Lemma 3.2 identifies the channel output with this mixture; the paper analyses Mix(A_GPS) this way (proof of Proposition 4.7)
--   - encoding: n copies → 0 < n; reason: Lemma 3.2 assumes n ≥ 1; the estimator divides by n
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Proposition 4.7, p. 29 (PDF 29)

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Proposition 4.7** (the `Mix(A_GPS)`-based plug-in estimator is sub-gamma), arXiv:2607.27117v1, p. 29. Let
`ρ ∈ ℂ^{d×d}` be a mixed state of rank at most `r` and `ρ̂` is the output of `Mix(A_GPS)` on `n ≥ 1` copies of `ρ`, purifying into `ℂ^d ⊗ ℂ^r` for any
`r` with `rank ρ ≤ r ≤ d` (a purification `|ψ₀⟩ ∈ ℂ^d ⊗ ℂ^r` of `ρ` is fixed; the law of `ρ̂` is
`mixJoint d r n ψ₀`, the output being `mixEst n v`). If `O` is positive semidefinite with
`‖O‖_∞ ≤ 1`, then `X = tr(O ρ̂)` is `(v, c)`-sub-gamma with `v = (2r tr(O²) + 4n tr(O² ρ))/n²`,
`c = 1/n`. More generally, for any observable `O` with `‖O‖_∞ ≤ 1`, `X` is `(2v, 2c)`-sub-gamma. -/
theorem proposition_4_7 (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀)
    (O : Matrix (Fin d) (Fin d) ℂ) (hOn : opNorm O ≤ 1) :
    let vpar : ℝ := (2 * r * rtr (O * O) + 4 * n * rtr (O * O * ρ)) / (n : ℝ) ^ 2
    let c : ℝ := 1 / (n : ℝ)
    (O.PosSemidef →
        IsSubGamma (mixJoint d r n ψ₀) (fun p => rtr (O * mixEst n p.2)) vpar c) ∧
      (O.IsHermitian →
        IsSubGamma (mixJoint d r n ψ₀) (fun p => rtr (O * mixEst n p.2)) (2 * vpar) (2 * c)) := by sorry

end SpecBeyondKW
