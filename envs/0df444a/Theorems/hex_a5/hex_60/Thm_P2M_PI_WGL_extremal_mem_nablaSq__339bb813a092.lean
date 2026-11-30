-- Prove2me | Theorems.hex_a5.hex_60.Thm_P2M_PI_WGL_extremal_mem_nablaSq__339bb813a092
-- name    : P2M_PI_WGL_extremal_mem_nablaSq__339bb813a092
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T05:02:37.506906+00:00
-- url     : https://prove2.me/theorems/a5602e45-1b65-562b-8cd7-b810b8820efd
-- title:
--   P2 M PI WGL extremal mem nabla Sq  339bb813a092: P2 M PI WGL extremal mem nabla Sq  339bb813a092
-- statement:
--   The P2 M PI WGL extremal mem nabla Sq  339bb813a092 construction uses the P2 M PI WGL extremal mem nabla Sq  339bb813a092 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GelfandTsetlinLowering/LiftDecomp.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GelfandTsetlinLowering/LiftDecomp.lean#L16-L17

import Definitions.hex_17.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftDefs
import Definitions.hex_a8.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftDecomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial

theorem P2M_PI_WGL_extremal_mem_nablaSq__339bb813a092 (n : ℕ) (mu : DomWeight n) : extremal ℂ n mu ∈ nablaSq ℂ n mu := by sorry

alias «PI».«WGL».«extremal_mem_nablaSq'» := P2M_PI_WGL_extremal_mem_nablaSq__339bb813a092
