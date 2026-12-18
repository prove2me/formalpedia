-- Prove2me | Theorems.hex_98.hex_c2.Thm_OptCorrEqEFG_flat_threshold_correct
-- name    : OptCorrEqEFG.flat_threshold_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:03.374962+00:00
-- url     : https://prove2.me/theorems/98c2d2f0-6b84-511a-8d92-cea7c49988f1
-- title:
--   The flat table represents the quantified-formula game
-- statement:
--   For a prenex DNF formula $\Phi$ with at least one variable and one term, the flat data form a valid threshold instance. There is a bijection between the nodes of $G_\Phi$ and the rows of this table that preserves the entire labelled game and the distinguished payoff objective. The validity condition includes perfect recall and ordering parents before children. This gives the semantic interpretation of the binary reduction.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 3, pp. 10–12 and Appendix C.1, pp. 27–29 (the gadget game for Theorem 1).

import Definitions.hex_79.hex_f5.Def_OptCorrEqEFG_QBFFlatData

theorem OptCorrEqEFG.flat_threshold_correct (Φ : OptCorrEqEFG.DNFQBF) (hn : 0 < Φ.n) (hm : 0 < Φ.m) :
    ∃ hv : Φ.flatThreshold.Valid, Φ.Represents ⟨Φ.flatThreshold,hv⟩ := by sorry
