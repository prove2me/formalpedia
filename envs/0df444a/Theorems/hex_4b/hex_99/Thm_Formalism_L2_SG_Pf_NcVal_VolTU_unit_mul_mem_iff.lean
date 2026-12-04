-- Prove2me | Theorems.hex_4b.hex_99.Thm_Formalism_L2_SG_Pf_NcVal_VolTU_unit_mul_mem_iff
-- name    : Formalism.L2.SG.Pf.NcVal.VolTU.unit_mul_mem_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:05:24.358717+00:00
-- url     : https://prove2.me/theorems/4b99f734-288d-5ab5-b249-e1877d4bc50d
-- title:
--   Vol TU: unit mul mem iff
-- statement:
--   The Vol TU construction uses the unit mul mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolTUnit.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/VolTUnit.lean#L43-L53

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

theorem Formalism.L2.SG.Pf.NcVal.VolTU.unit_mul_mem_iff {c : Fv F v} (hc : Valued.v c = 1) (x : Fv F v ⊗[F] E) :
    sc (E := E) v c * x ∈ OEv (E := E) v ↔ x ∈ OEv (E := E) v := by sorry
