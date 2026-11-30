-- Prove2me | Theorems.hex_b5.hex_4d.Thm_STOC2027BoolCSP_Approximation_eq_38_sign_stability
-- name    : STOC2027BoolCSP.Approximation.eq_38_sign_stability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:03:24.083181+00:00
-- url     : https://prove2.me/theorems/b54d16a8-f853-5ae6-9f2c-9423cc257a5a
-- title:
--   Sign stability of finite-bit scores
-- statement:
--   Let $Z=(Z_1,\dots,Z_N)$ be a standard Gaussian vector and $\tilde Z$ a random vector on the same probability space with $\mathbb E|Z_j-\tilde Z_j|\le\kappa$ for every $j$. Let $A$ be a real $N\times N$ matrix with unit rows, $\sum_j A_{ij}^2=1$, and $\tilde A$ a real matrix with $\|\tilde A-A\|_{\mathrm{op}}\le\mu\le1$. Write $S=AZ$ for the ideal scores and $\tilde S=\tilde A\tilde Z$ for the computed scores. Then for every threshold $h_0>0$,
--   $$\Pr\bigl[\exists i:\ \operatorname{sgn}(\tilde S_i)\ne\operatorname{sgn}(S_i)\bigr]\ \le\ N\Bigl(h_0+\frac{N(\mu+2\kappa)}{h_0}\Bigr),$$
--   signs taken with ties broken at $+1$.
--
--   This is the sign-stability estimate (37)–(38) of Section 7.4: each ideal score is standard normal, so it is within $h_0$ of zero with probability at most $\sqrt{2/\pi}\,h_0\le h_0$; Markov's inequality controls a score error larger than $h_0$, and a union bound covers all $N$ coordinates. (The bound $N(\mu+2\kappa)$ on $\mathbb E|S_i-\tilde S_i|$ is cruder than the paper's $\mu+2\sqrt N\kappa$; the parameters of the pipeline absorb the difference.)
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (Zheng-He-Xie), mission paper, Section 7.4, equations (37)-(38), p. 19

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open MeasureTheory ProbabilityTheory Matrix

namespace STOC2027BoolCSP.Approximation

/-- Equations (37)–(38), printed p. 19 (sign stability): let `Z` be a standard normal vector in
`ℝ^N` and `Z̃` a coupled vector with `E|Z_j - Z̃_j| ≤ κ` for every `j`; let `A` have unit rows
and `‖Ã - A‖_op ≤ μ ≤ 1`. Then for every threshold `h_0 > 0` the ideal scores `S = AZ` and the
computed scores `S̃ = ÃZ̃` have some differing sign (ties at `+1`) with probability at most
`N (h_0 + N(μ + 2κ)/h_0)`. -/
theorem eq_38_sign_stability {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) (Z Zt : Ω → Fin N → ℝ) (hZm : Measurable Z)
    (hZtm : Measurable Zt) (hZ : P.map Z = Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (κ : ℝ) (hint : ∀ j, Integrable (fun ω => |Z ω j - Zt ω j|) P)
    (hκ : ∀ j, ∫ ω, |Z ω j - Zt ω j| ∂P ≤ κ)
    (A At : Matrix (Fin N) (Fin N) ℝ) (hA : ∀ i, ∑ j, A i j ^ 2 = 1)
    (μ : ℝ) (hμ : opNorm (At - A) ≤ μ) (hμ1 : μ ≤ 1) (h0 : ℝ) (hh0 : 0 < h0) :
    P.real {ω | ∃ i, ConjInstance.signB ((At *ᵥ Zt ω) i) ≠ ConjInstance.signB ((A *ᵥ Z ω) i)} ≤
      N * (h0 + N * (μ + 2 * κ) / h0) := by
  sorry

end STOC2027BoolCSP.Approximation
