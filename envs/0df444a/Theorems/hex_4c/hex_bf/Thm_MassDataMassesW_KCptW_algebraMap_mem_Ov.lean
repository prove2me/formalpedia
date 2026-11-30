-- Prove2me | Theorems.hex_4c.hex_bf.Thm_MassDataMassesW_KCptW_algebraMap_mem_Ov
-- name    : MassDataMassesW.KCptW.algebraMap_mem_Ov
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:53:59.54114+00:00
-- url     : https://prove2.me/theorems/4cbff2fe-5114-5874-afd9-343f98f95455
-- title:
--   KCpt W: algebra Map mem Ov
-- statement:
--   The KCpt W construction uses the algebra Map mem Ov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/AlgebraMapMemOv.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/AlgebraMapMemOv.lean#L32-L35

import Definitions.hex_3d.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactOhat
import Definitions.hex_86.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_AlgebraMapMemOv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem MassDataMassesW.KCptW.algebraMap_mem_Ov (v : HeightOneSpectrum (𝓞 F)) {c : F} (hc : IsIntegral ℤ c) :
    algebraMap F (Fv F v) c ∈ v.adicCompletionIntegers F := by sorry
