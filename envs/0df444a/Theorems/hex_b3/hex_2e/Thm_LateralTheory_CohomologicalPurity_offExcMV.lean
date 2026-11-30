-- Prove2me | Theorems.hex_b3.hex_2e.Thm_LateralTheory_CohomologicalPurity_offExcMV
-- name    : LateralTheory.CohomologicalPurity.offExcMV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:44:28.144021+00:00
-- url     : https://prove2.me/theorems/b32e7ac9-7f50-4d23-b242-878ffe703567
-- title:
--   Cohomological Purity: off Exc MV
-- statement:
--   The Cohomological Purity construction uses the off Exc MV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L82-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L82-L105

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

theorem LateralTheory.CohomologicalPurity.offExcMV : OffExcMV := by sorry
