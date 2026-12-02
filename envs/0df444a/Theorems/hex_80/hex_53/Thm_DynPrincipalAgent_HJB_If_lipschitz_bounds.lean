-- Prove2me | Theorems.hex_80.hex_53.Thm_DynPrincipalAgent_HJB_If_lipschitz_bounds
-- name    : DynPrincipalAgent.HJB.If_lipschitz_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:56:31.185699+00:00
-- url     : https://prove2.me/theorems/80533bfe-ce68-5c1e-a90e-420846519a90
-- title:
--   (2.12): $0<\partial_yI^f\le\Lambda_0$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $s\in[0,T]$. Let $I^f(\theta;s,\cdot)$ be the inverse of $\eta\mapsto f(\theta;s,\eta)$ on $(-\infty,C_0]$ (2.10), defined for $y\le f(\theta;s,C_0)$. Then for all $y_2<y_1\le f(\theta;s,C_0)$,
--   $$0<I^f(\theta;s,y_1)-I^f(\theta;s,y_2)\le\Lambda_0\,(y_1-y_2).$$
--
--   This is the bound $0<\partial_yI^f\le\Lambda_0$ of (2.12), in difference form. It follows from the strict monotonicity of $f$ in $\eta$ and $\partial_\eta f\ge1/\Lambda_0$ on $(-\infty,C_0]$. It says that the payment needed to deliver a running utility $y$ is an increasing, $\Lambda_0$-Lipschitz function of $y$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.10)-(2.12), p. 9, with Assumption 2.2 (i), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem If_lipschitz_bounds {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) {y₁ y₂ : ℝ} (hy : y₂ < y₁) (hy₁ : y₁ ≤ M.f θ s M.C₀) :
    0 < M.If θ s y₁ - M.If θ s y₂ ∧ M.If θ s y₁ - M.If θ s y₂ ≤ M.Λ₀ * (y₁ - y₂) := by sorry
end DynPrincipalAgent.HJB
