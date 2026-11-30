-- Prove2me | Theorems.hex_c0.hex_2c.Thm_IncoherentPurity_Adaptive_gue_opnorm_tail
-- name    : IncoherentPurity.Adaptive.gue_opnorm_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:55:39.212776+00:00
-- url     : https://prove2.me/theorems/c02cb90b-360d-4886-8102-a2efb43c8fa5
-- title:
--   Operator-norm tail of a Gaussian traceless Hermitian matrix
-- statement:
--   **Operator-norm tail of a Gaussian traceless Hermitian matrix.**
--
--   There is an absolute constant $C>0$ with the following property. Let $d\ge1$, let $(B_1,\dots,B_{d^2-1})$ be an orthonormal basis of the traceless Hermitian $d\times d$ matrices, let $v>0$, and let $\theta\sim N(0,vI)$. Then the random matrix $M=\sum_i\theta_iB_i$ satisfies
--   $$\Pr\Bigl(\|M\|_{\mathrm{op}}>C\sqrt{dv}\Bigr)\le e^{-d}.$$
--
--   This is the operator-norm part of the bound on the hard instance in Chen–Huang–Li–Liu's lower bound for mixedness testing: with high probability, the random perturbation of the maximally mixed state is small enough that $I/d+M$ is a valid quantum state.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Lemma 6.2 (p.14) and Appendix C; Vershynin, High-Dimensional Probability, Corollary 4.4.8 (epsilon-net argument)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Operator-norm tail of the traceless Hermitian Gaussian (GUE*) matrix `M = Σ θᵢBᵢ`,
`θ ~ N(0, v I)`: CLHL22 Lemma 6.2 (p.14, proof in Appendix C) / Vershynin, HDP Cor. 4.4.8
(ε-net: `x†Mx ~ N(0, ≤ v)` for unit `x`, net of size `81^d`). -/
theorem gue_opnorm_tail : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → ∀ (E : Encoding d) (v : ℝ), 0 < v →
  gaussianPrior (gaussDim d) v {θ | C * Real.sqrt ((d : ℝ) * v) < opNorm (perturbation E θ)} ≤
    ENNReal.ofReal (Real.exp (-(d : ℝ))) := by
  sorry

end IncoherentPurity.Adaptive
