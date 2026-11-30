-- Prove2me | Theorems.hex_d9.hex_96.Thm_PI_UnitaryGroupMassFormula_CntFormula_hermitianDivisible_eq_smul
-- name    : PI.UnitaryGroupMassFormula.CntFormula.hermitianDivisible_eq_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:01.687215+00:00
-- url     : https://prove2.me/theorems/d9965133-5ecf-5b5c-a1f4-309b850beaf0
-- title:
--   Cnt Formula: hermitian Divisible eq smul
-- statement:
--   The Cnt Formula construction uses the hermitian Divisible eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrbitCountSecondStage.lean#L48-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/OrbitCountSecondStage.lean#L48-L85

import Mathlib
import Definitions.hex_a4.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DsumCancel
import Definitions.hex_8c.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IsIntIntCast
import Definitions.hex_37.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrbitCountSecondStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.hermitianDivisible_eq_smul (D : Formalism.BasicNotions.D7) {T : D.host.E} (T' : D.host.E) (F0 : FlagG (VS D) D.R.rS T)
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hF : FixedOK D F0 Λ) (Z : MatZ D)
    {x y : (Fin D.R.rS → (VS D).V) × (VS D).V} (hx : Good D T' F0 Λ Z x) (hy : Good D T' F0 Λ Z y)
    (hw : pWf D x = pWf D y) : hermP D Z x = hermP D Z y := by sorry
