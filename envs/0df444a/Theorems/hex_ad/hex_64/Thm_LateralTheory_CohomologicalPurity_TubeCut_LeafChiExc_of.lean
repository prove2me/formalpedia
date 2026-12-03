-- Prove2me | Theorems.hex_ad.hex_64.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafChiExc_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafChiExc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:01:24.946192+00:00
-- url     : https://prove2.me/theorems/ad64fc80-9ade-5ac8-90ef-d68036b05f1f
-- title:
--   Tube Cut: Leaf Chi Exc of
-- statement:
--   The Tube Cut construction uses the Leaf Chi Exc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L62-L65

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafChiExc_of (hS : LeafChiSq) : LeafChiExc := by sorry
