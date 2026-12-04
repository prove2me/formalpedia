-- Prove2me | Theorems.hex_61.hex_1a.Thm_Formalism_L2_SG_Pf_NcVal_VolTU_val_eq_one_of_absV
-- name    : Formalism.L2.SG.Pf.NcVal.VolTU.val_eq_one_of_absV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:10:05.548917+00:00
-- url     : https://prove2.me/theorems/611a1907-8d38-5d2e-b5cc-74ba88344e58
-- title:
--   Vol TU: val eq one of abs V
-- statement:
--   The Vol TU construction uses the val eq one of abs V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolTUnit.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolTUnit.lean#L71-L80

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTSt
import Definitions.hex_da.hex_69.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolTUnit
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
open Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.L2.SG.Pf.NcVal.VolTU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.SG.Pf.NcVal.VolTU.val_eq_one_of_absV {x : Fv F v} (h : absV v x = 1) : Valued.v x = 1 := by sorry
