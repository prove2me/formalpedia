-- Prove2me | Theorems.hex_56.hex_6c.Thm_PI_ScPiBuildW_Asm_cont_uMat
-- name    : PI.ScPiBuildW.Asm.cont_uMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:37:37.511647+00:00
-- url     : https://prove2.me/theorems/566cb3a2-ee2a-4e19-81d3-15ef1d108eac
-- title:
--   Asm: cont u Mat
-- statement:
--   The Asm construction uses the cont u Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/InnerOfNorm.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorFrameConstruction/InnerOfNorm.lean#L28-L29

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_PeriodIntegrals_ScPiExists
import Definitions.hex_03.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_LocalFramePreservesOrthogonal
import Definitions.hex_24.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_LocFrame
import Definitions.hex_9c.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_ContinuousOnTensOp
import Definitions.hex_f9.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorFrameConstruction_InnerOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped InnerProductSpace
open PI PI.ScPiBuildW PI.ScPiBuildW.Asm
open PI.ScPiExists Formalism.MainNotions.S

theorem PI.ScPiBuildW.Asm.cont_uMat (I : AutInst) (v : InfinitePlace I.F) : Continuous fun s : I.Ginf => uMat (s v) := by sorry
