-- Prove2me | Theorems.hex_be.hex_41.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafFstHoc_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafFstHoc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:28.801361+00:00
-- url     : https://prove2.me/theorems/be415aca-a028-559b-83dc-1c6f6a8bd841
-- title:
--   Tube Cut: Leaf Fst Hoc of
-- statement:
--   The Tube Cut construction uses the Leaf Fst Hoc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L86-L87

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafFstHoc_of (hL : LeafLevel) (hS : LeafSum) (hU : LeafUnivSum) : LeafFstHoc := by sorry
