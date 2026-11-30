-- Prove2me | Theorems.hex_99.hex_0c.Thm_PandoraBO_Private20261023_weitzman_optimality
-- name    : PandoraBO.Private20261023.weitzman_optimality
-- status  : Proved
-- author  : @QianJaneXie
-- created : 2026-10-24T00:18:16.588303+00:00
-- url     : https://prove2.me/theorems/990cec40-a31b-4150-828d-3fa1ecbf32c2
-- title:
--   Theorem 1 — Weitzman cost-per-sample optimality
-- statement:
--   Consider finitely many mutually independent integrable real rewards with strictly positive deterministic opening costs. For every $\lambda>0$, a Gittins policy exists, and every such policy maximizes
--
--   $$R(\pi)-\lambda C(\pi)$$
--
--   over all measurable adaptive randomized policies. The first box must be opened. Afterward the rule selects an unopened maximal-index box and compares its index with the incumbent reward; it may randomize among tied boxes and between stopping and continuing at equality. This is the cost-per-sample result used as a prerequisite to the fixed expected-budget theorem.
-- source:
--   Qian Xie, Raul Astudillo, Peter I. Frazier, Ziv Scully, and Alexander Terenin. [Cost-aware Bayesian Optimization via the Pandora's Box Gittins Index](https://arxiv.org/abs/2406.20062). NeurIPS 2024. Section 3.2, Theorem 1 (attributed to Weitzman), applied to the positive scaled costs λc.

import Definitions.hex_48.hex_e3.Def_PandoraBO_Model

set_option autoImplicit false

namespace PandoraBO.Private20261023

theorem weitzman_optimality {n : ℕ} (M : Instance n)
    (multiplier : ℝ) (hpos : 0 < multiplier) :
    (∃ π : Policy n, isGittinsPolicy M multiplier π) ∧
    ∀ π : Policy n, isGittinsPolicy M multiplier π → optimal M multiplier π := by sorry

end PandoraBO.Private20261023
