-- Prove2me | Theorems.hex_5f.hex_36.Thm_PI_UnitaryGroupMassFormula_GsFr_gsFrames_of_local
-- name    : PI.UnitaryGroupMassFormula.GsFr.gsFrames_of_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:56:52.580231+00:00
-- url     : https://prove2.me/theorems/5f36699a-1af0-5750-8e62-93f7f0377e9c
-- title:
--   Gs Fr: gs Frames of local
-- statement:
--   The Gs Fr construction uses the gs Frames of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GsFramesOfLocal.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GsFramesOfLocal.lean#L8-L9

import Definitions.hex_5c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PartEq
import Definitions.hex_9d.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram

theorem PI.UnitaryGroupMassFormula.GsFr.gsFrames_of_local (hL : GfLocal) : GsFrames := by sorry
