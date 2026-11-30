-- Prove2me | Theorems.hex_d4.hex_be.Thm_ForestPersuasion_Compact_cfeas_to_scheme
-- name    : ForestPersuasion.Compact.cfeas_to_scheme
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:17.615796+00:00
-- url     : https://prove2.me/theorems/d4be9f57-ea7f-4eaf-850b-805604e4d351
-- title:
--   Every feasible compact-LP point is realized by a signaling scheme
-- statement:
--   Let $I$ be a valid instance with symmetric utility $u(S)=f(|S|)$ and let $(\mathrm{val},W,Y)$ be a feasible point of the compact LP. Then there is a signaling scheme $\Sigma$ (over some signal type) with
--
--   $$V(\Sigma)=\mathrm{val}.$$
--
--   The scheme is built top-down along the forest, as in the tightness argument for LP (2): the dummy root draws the state of nature and a target total count, and each node, given its state $(g,\kappa)$, draws the states of its children so that their contributions add up to $\kappa$, independently of the state of nature given its own state. Each receiver is sent its state (and its own chain of partial counts); the martingale constraints make its posterior equal to the grid value $\tau_g$, so it adopts exactly when $\tau_g\ge t_i$, and the root count is the number of adopters.
-- source:
--   Zabarnyi, Designing Information in a Forest: Algorithmic Aspects, STOC 2027 submission #271, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/271.pdf, §5 (proof of Theorem 9: tightness of LP (2), the recursive construction of X'), pp. 12-13

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP

namespace ForestPersuasion.Compact
open ForestPersuasion.Symmetric

/-- Every feasible point of the compact LP is realized by a signaling scheme whose sender value
is the objective value. -/
theorem cfeas_to_scheme (I : Instance) (val : ℝ)
    (W : Fin (I.val.n + 1) → Fin (I.val.n + 1) → St I.val.n → Fin (I.val.n + 1) → ℝ)
    (Y : Fin (I.val.n + 1) → Fin I.val.n → St I.val.n → Fin (I.val.n + 1) → St I.val.n → ℝ)
    (h : CFeas I.val val W Y) :
    ∃ (M : Type) (σ : Scheme I.val.n M), value I.val.model I.utility σ = val := by
  sorry

end ForestPersuasion.Compact
