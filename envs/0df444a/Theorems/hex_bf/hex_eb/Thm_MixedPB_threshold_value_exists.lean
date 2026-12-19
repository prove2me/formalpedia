-- Prove2me | Theorems.hex_bf.hex_eb.Thm_MixedPB_threshold_value_exists
-- name    : MixedPB.threshold_value_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:51:04.541435+00:00
-- url     : https://prove2.me/theorems/bfebcdbd-921e-534b-8b9f-9843cec44ab0
-- title:
--   The Value-Based threshold value v* exists
-- statement:
--   **The Value-Based threshold value is well defined.**
--
--   Fix a PB instance with a finite project set $P$, costs $c$, supporter sets $N_q$, and satisfaction values $\mu$, with project values $v(q)=|N_q|\mu(q)/c(q)$. Fix pre-selected projects $P_0$ and an MES budget $B_{\text{MES}}$. A project $q\notin P_0$ is *eligible* if
--
--   $$
--   c\bigl(\{q'\in P_0: v(q')\ge v(q)\}\bigr)+c(q)\le B_{\text{MES}} .
--   $$
--
--   The *threshold value* $v^*$ of the Value-Based method (Method 4) is the largest value $v(q)$ of an eligible project, or $v^*=0$ if no project is eligible.
--
--   For every instance, $P_0$, and $B_{\text{MES}}$, a threshold value $v^*$ exists. Hence the Value-Based payments
--   $$\pi_i=\sum_{p\in P_0\cap A_i}\frac{\mu(p)}{\max\{v(p),v^*\}}$$
--   are always defined.
--
--   **Formalization Note** Uses `IsThresholdValue` and `ThresholdEligible` from `Definitions.Def_MixedPB_ValueBased`.
-- source:
--   arXiv:2606.23320v2, Section 3, Method 4 (Value-Based): definition of the threshold value v*

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

/-- The threshold value `v*` of the Value-Based method (Method 4) is well defined: for every
instance, pre-selected set `P₀` and MES budget `B_MES`, a threshold value exists (the maximum
value of an eligible project, or `0` if no project is eligible). -/
theorem threshold_value_exists {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES : ℝ) (P₀ : Finset P) :
    ∃ vstar, IsThresholdValue I μ B_MES P₀ vstar := by sorry

end MixedPB
