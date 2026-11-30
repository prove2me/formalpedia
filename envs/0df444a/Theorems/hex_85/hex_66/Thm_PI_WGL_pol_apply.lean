-- Prove2me | Theorems.hex_85.hex_66.Thm_PI_WGL_pol_apply
-- name    : PI.WGL.pol_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:00:04.99506+00:00
-- url     : https://prove2.me/theorems/85663bd8-73ff-4a84-8e03-283ca5ebe86d
-- title:
--   WGL: pol apply
-- statement:
--   The WGL construction uses the pol apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GelfandTsetlinLowering/CapelliOps.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GelfandTsetlinLowering/CapelliOps.lean#L17-L19

import Definitions.hex_61.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_ZScalarVanish
import Definitions.hex_09.hex_3b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SatisfiesGlRelationsBilinearLeft
import Definitions.hex_43.hex_a2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_RowDivStable
import Definitions.hex_03.hex_75.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_HWRaise
import Definitions.hex_67.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_CapelliOps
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

theorem PI.WGL.pol_apply (R : Type) [CommRing R] {r m : ℕ} (a b : Fin r) (f : MvPolynomial (Fin r × Fin m) R) :
    pol R a b f = ∑ s : Fin m, X (a, s) * pderiv (b, s) f := by sorry
