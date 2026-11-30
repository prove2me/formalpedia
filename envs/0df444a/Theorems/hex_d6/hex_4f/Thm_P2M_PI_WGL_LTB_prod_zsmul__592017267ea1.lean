-- Prove2me | Theorems.hex_d6.hex_4f.Thm_P2M_PI_WGL_LTB_prod_zsmul__592017267ea1
-- name    : P2M_PI_WGL_LTB_prod_zsmul__592017267ea1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T07:56:16.71884+00:00
-- url     : https://prove2.me/theorems/d64fa4d9-9435-4d64-ba93-5b1bf54fd7e3
-- title:
--   P2 M PI WGL LTB prod zsmul  592017267ea1: P2 M PI WGL LTB prod zsmul  592017267ea1
-- statement:
--   The P2 M PI WGL LTB prod zsmul  592017267ea1 construction uses the P2 M PI WGL LTB prod zsmul  592017267ea1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GelfandTsetlinLowering/LiftTupleB.lean#L251-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GelfandTsetlinLowering/LiftTupleB.lean#L251-L253

import Definitions.hex_e1.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleM
import Definitions.hex_a9.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_LiftTupleB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL PI.WGL.LTB
open Formalism.BasicNotions Formalism.GradedWeylDivisibility MvPolynomial PI.WGL.LTM

theorem P2M_PI_WGL_LTB_prod_zsmul__592017267ea1 {R : Type*} [CommRing R] {K : ℕ} (a : Fin K → ℤ) (x : Fin K → R) :
    ∏ k, (a k • x k) = (∏ k, a k) • ∏ k, x k := by sorry

alias «PI».«WGL».«LTB».«prod_zsmul'» := P2M_PI_WGL_LTB_prod_zsmul__592017267ea1
