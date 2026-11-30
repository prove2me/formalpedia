-- Prove2me | Theorems.hex_a7.hex_23.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafMLev_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafMLev_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:01.014386+00:00
-- url     : https://prove2.me/theorems/a7239f33-cc2c-5985-94e9-bf9a2e2e2348
-- title:
--   Tube Cut: Leaf MLev of
-- statement:
--   The Tube Cut construction uses the Leaf MLev of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMLevPf.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafMLevPf.lean#L10-L30

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_15.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafMLevPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafMLev_of : LeafMLev := by sorry
