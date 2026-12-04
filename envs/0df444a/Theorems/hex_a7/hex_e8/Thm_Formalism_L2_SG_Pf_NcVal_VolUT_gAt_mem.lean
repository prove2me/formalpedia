-- Prove2me | Theorems.hex_a7.hex_e8.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_gAt_mem
-- name    : Formalism.L2.SG.Pf.NcVal.VolUT.gAt_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:34.782154+00:00
-- url     : https://prove2.me/theorems/a7e88969-71f8-5831-918f-70b4231ddb00
-- title:
--   Vol UT: g At mem
-- statement:
--   The Vol UT construction uses the g At mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTyp.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolUTyp.lean#L76-L82

import Mathlib
import Definitions.hex_95.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUArith
import Definitions.hex_6d.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolULeaf
import Definitions.hex_e9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTr
import Definitions.hex_5e.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolumeDeepCongruenceOfFubini
import Definitions.hex_66.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
  NumberField IsDedekindDomain
open scoped ENNReal TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcVal.VolUT
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcVal.VolUT.gAt_mem (v : PlX X) (hv : TypAt X v) : ((gAt X v : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal := by sorry
