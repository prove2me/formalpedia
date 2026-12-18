-- Prove2me | Theorems.hex_b9.hex_2c.Thm_SelectionBiasReg_theorem_E_7
-- name    : SelectionBiasReg.theorem_E_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:49.201647+00:00
-- url     : https://prove2.me/theorems/b92c0bab-beb9-5db1-a06c-1b64c505938b
-- title:
--   Theorem E.7 — $\sqrt n(\hat\beta-\beta^\star)\to_dN(0,M^{-1}BM^{-1})$
-- statement:
--   Suppose $d$ is fixed, $X\perp\xi$, $E\|X\|_2^4<\infty$ and Assumptions 4–6 hold. Then $\sqrt n(\hat\beta-\beta^\star)\to_dN(0,\Sigma)$ with $\Sigma=M^{-1}BM^{-1}$, $M=E[XX^\top]$ and $B=E[\xi^2XX^\top/s(X,Y)]$.
--
--   Differences from the source:
--   - encoding: $\to_d N(0,\Sigma)$ → Mathlib's `TendstoInDistribution` to `multivariateGaussian 0 Σ`; reason: weak convergence of laws
--   - encoding: estimator (26) from $n$ samples → the first $n$ observations of an i.i.d. sequence; Mathlib's matrix inverse; reason: the singular event has vanishing probability
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem E.7, p. 70

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem E.7 (Asymptotic Confidence Intervals)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Theorem E.7, p. 70). Let `β̂` be the estimator (26) and `β⋆` the target (23).
Suppose `d` is fixed, `X ⊥ ξ` as in Definition 4, `E‖X‖₂⁴ < ∞`, and Assumptions 4, 5 and 6 hold with
overlap constant `α > 0`. Then `√n (β̂ − β⋆) →d N(0, Σ)` with `Σ = M⁻¹ B M⁻¹`, `M := E[XX⊤]` and
`B := E[(ξ²/s(X, Y)) XX⊤]`.

**Formalization Note.** The sample is i.i.d. from Appendix E's instance of Definition 4
(`IPWSample`), `β̂ = β̂_n` uses the first `n` observations, and `→d` is Mathlib's convergence in
distribution (weak convergence of the laws) to the Gaussian `multivariateGaussian 0 Σ` on `ℝ^d`.
`E‖X‖⁴ < ∞` is the integrability of `‖X‖⁴`. -/
theorem theorem_E_7 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ)
    (hS : IPWSample P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P (ξ 0))
    (h5 : Assumption5 P (X 0)) (h6 : Assumption6 s α)
    (hX4 : Integrable (fun ω => ‖X 0 ω‖ ^ 4) P) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • (betaHatN s β X ξ U n ω - β)) Filter.atTop id
      (fun _ => P)
      (multivariateGaussian 0 ((secondMoment P (X 0))⁻¹ * meatB P s β (X 0) (ξ 0) *
        (secondMoment P (X 0))⁻¹)) := by sorry

end SelectionBiasReg
