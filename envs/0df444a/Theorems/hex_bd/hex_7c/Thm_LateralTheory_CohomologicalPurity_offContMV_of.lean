-- Prove2me | Theorems.hex_bd.hex_7c.Thm_LateralTheory_CohomologicalPurity_offContMV_of
-- name    : LateralTheory.CohomologicalPurity.offContMV_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:09.736668+00:00
-- url     : https://prove2.me/theorems/bd7cf180-ef1b-51a5-82c0-1b16b52a0070
-- title:
--   Cohomological Purity: off Cont MV of
-- statement:
--   The Cohomological Purity construction uses the off Cont MV of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L75-L77

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.offContMV_of (hE : OffExcMV) (hC : OffChaseMV) : OffContMV := by sorry
