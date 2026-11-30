-- Prove2me | Theorems.hex_bd.hex_c3.Thm_Formalism_IndefR_Tow_SobPf_Avg_integrable_of_continuousOn
-- name    : Formalism.IndefR.Tow.SobPf.Avg.integrable_of_continuousOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:55.67314+00:00
-- url     : https://prove2.me/theorems/bdc38b21-e593-5164-b68e-f388b4f65f35
-- title:
--   Avg: integrable of continuous On
-- statement:
--   The Avg construction uses the integrable of continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAvg.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfAvg.lean#L16-L19

import Definitions.hex_96.hex_36.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ContOnPIterAvgTerm
import Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Avg
variable {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup F]

theorem Formalism.IndefR.Tow.SobPf.Avg.integrable_of_continuousOn {μ : Measure X} [IsFiniteMeasure μ] {K : Set X} (hK : IsCompact K)
    (hKm : MeasurableSet K) (hμK : μ Kᶜ = 0) {f : X → F} (hf : ContinuousOn f K) : Integrable f μ := by sorry
