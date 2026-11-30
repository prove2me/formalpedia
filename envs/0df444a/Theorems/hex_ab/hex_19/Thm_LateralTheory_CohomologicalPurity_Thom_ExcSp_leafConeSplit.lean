-- Prove2me | Theorems.hex_ab.hex_19.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafConeSplit
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafConeSplit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:53:56.269453+00:00
-- url     : https://prove2.me/theorems/ab192781-ef31-5f91-ba71-115b5a8eff60
-- title:
--   Exc Sp: leaf Cone Split
-- statement:
--   The Exc Sp construction uses the leaf Cone Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHsRelPfSplit.lean#L19-L51

import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex Pretriangulated
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafConeSplit : LeafConeSplit := by sorry
