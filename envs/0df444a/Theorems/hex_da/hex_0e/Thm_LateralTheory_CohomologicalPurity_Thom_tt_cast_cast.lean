-- Prove2me | Theorems.hex_da.hex_0e.Thm_LateralTheory_CohomologicalPurity_Thom_tt_cast_cast
-- name    : LateralTheory.CohomologicalPurity.Thom.tt_cast_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:15.423965+00:00
-- url     : https://prove2.me/theorems/da0e8b16-b4ca-50ac-9409-56ac1b124628
-- title:
--   Thom: tt cast cast
-- statement:
--   The Thom construction uses the tt cast cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L8-L10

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

theorem LateralTheory.CohomologicalPurity.Thom.tt_cast_cast {q : ℕ} {E : Spc} {n i n' i' n'' i'' : ℤ} (h1 : n = n') (h2 : i = i') (h3 : n' = n'')
    (h4 : i' = i'') (a : Ht q E n i) : Ht.cast h3 h4 (Ht.cast h1 h2 a) = Ht.cast (h1.trans h3) (h2.trans h4) a := by sorry
