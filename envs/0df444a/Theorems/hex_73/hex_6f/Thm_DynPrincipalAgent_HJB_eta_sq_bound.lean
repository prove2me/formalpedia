-- Prove2me | Theorems.hex_73.hex_6f.Thm_DynPrincipalAgent_HJB_eta_sq_bound
-- name    : DynPrincipalAgent.HJB.eta_sq_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:56:31.672841+00:00
-- url     : https://prove2.me/theorems/736fc81a-9a90-5d8e-9948-a3a66296f8fe
-- title:
--   (2.12): $|\eta|^2\le C\,[1-f(\theta;s,\eta)]$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$ and a time $s\in[0,T]$. Then for every payment $\eta\le C_0$,
--   $$|\eta|^2\le\big(2C_0^2+4\Lambda_0\big)\big(1-f(\theta;s,\eta)\big).$$
--
--   This is the estimate $|\eta|^2\le C(\Lambda_0)\,[1-f(\theta;s,\eta)]$ of (2.12), with an explicit constant. It bounds the size of a payment by the agent's disutility from it, and is used for the a priori estimates (2.20) and in Section 6. The constant necessarily depends on $C_0$ as well: at $\eta=C_0$ the right-hand factor $1-f(\theta;s,C_0)$ is at most $1+\Lambda_0$, while the left side is $C_0^2$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, (2.10)-(2.12), p. 9, with Assumption 2.2 (i), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem eta_sq_bound {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by sorry
end DynPrincipalAgent.HJB
