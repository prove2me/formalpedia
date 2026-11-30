-- Prove2me | Theorems.hex_72.hex_59.Thm_LateralTheory_CohomologicalPurity_Thom_tt_cup_cast_right
-- name    : LateralTheory.CohomologicalPurity.Thom.tt_cup_cast_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:16.129922+00:00
-- url     : https://prove2.me/theorems/7259884a-46c8-5c59-86b9-1d59dac001e9
-- title:
--   Thom: tt cup cast right
-- statement:
--   The Thom construction uses the tt cup cast right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L16-L18

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_eb.hex_74.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauTopPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.tt_cup_cast_right {q : ℕ} {E : Spc} {n i m j m' j' : ℤ} (h1 : m = m') (h2 : j = j') (a : Ht q E n i)
    (b : Ht q E m j) : cup q a (Ht.cast h1 h2 b) = Ht.cast (by rw [h1]) (by rw [h2]) (cup q a b) := by sorry
