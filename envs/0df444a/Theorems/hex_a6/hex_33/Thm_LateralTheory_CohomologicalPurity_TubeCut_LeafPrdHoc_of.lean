-- Prove2me | Theorems.hex_a6.hex_33.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafPrdHoc_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafPrdHoc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:38.994045+00:00
-- url     : https://prove2.me/theorems/a633ec5e-1ce0-5b23-b04f-bd77c3e02d53
-- title:
--   Tube Cut: Leaf Prd Hoc of
-- statement:
--   The Tube Cut construction uses the Leaf Prd Hoc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdHocPfX.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdHocPfX.lean#L43-L50

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_6f.hex_1f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdHocPfX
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafPrdHoc_of (lvl : LeafPrdLevel) (L : LeafLevel) (S : LeafSum) (HS : LeafHsSum) (AN : LeafActNat) :
    LeafPrdHoc := by sorry
