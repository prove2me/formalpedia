-- Prove2me | Theorems.hex_7f.hex_07.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafExcAff_pf
-- name    : LateralTheory.CohomologicalPurity.TubeCut.leafExcAff_pf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:55:25.888766+00:00
-- url     : https://prove2.me/theorems/7f07d520-82a2-4b00-84ce-fc09346a3e89
-- title:
--   Tube Cut: leaf Exc Aff pf
-- statement:
--   The Tube Cut construction uses the leaf Exc Aff pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcAffPf.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcAffPf.lean#L28-L49

import Definitions.hex_d0.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfNbhd
import Definitions.hex_60.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcAffPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.leafExcAff_pf : LeafExcAff := by sorry
