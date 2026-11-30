-- Prove2me | Theorems.hex_c4.hex_42.Thm_MemOracleLB_Optimization_T33_second_moment_le
-- name    : MemOracleLB.Optimization.T33.second_moment_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:03.409899+00:00
-- url     : https://prove2.me/theorems/c442a4ac-bdb2-5231-9e7e-66107a39ae31
-- title:
--   Second moments bounded by Gaussian relative entropy
-- statement:
--   Let $\mu$ be a probability measure on $\mathbb R^d$ with finite Gaussian relative entropy $k=D_{\mathrm{KL}}(\mu\,\|\,\gamma_d)$ and finite second moment. Then for every unit vector $u$,
--
--   $$
--   \int\langle u,x\rangle^2\,d\mu(x)\ \le\ 4k+2\log 2 .
--   $$
--
--   This follows from the Donsker–Varadhan inequality applied to $\langle u,x\rangle^2/4$, since $\mathbb E_{\gamma_d}e^{\langle u,x\rangle^2/4}=\sqrt2$. In the proof of Theorem 3.3 it gives $M_i\preceq (6d/d_0)I_d$ for rows with $k_i\le d/d_0$.
-- source:
--   Vempala, A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model (STOC 2027 #365), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/365.pdf, proof of Theorem 3.3, bound $u^\top M_i u\le 4k_i+2\log 2$ (PDF p.16, printed p.15); Lemma 2.1(a)

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33

theorem second_moment_le {d : ℕ} (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (hK : gaussianEntropy μ ≠ ⊤) (h2 : SecondMomentFinite μ) (u : E d) (hu : ‖u‖ = 1) :
    ∫ x, ⟪u, x⟫ ^ 2 ∂μ ≤ 4 * (gaussianEntropy μ).toReal + 2 * Real.log 2 := by sorry

end MemOracleLB.Optimization.T33
