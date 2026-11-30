-- Prove2me | Theorems.hex_77.hex_64.Thm_GlobalTheory_TypeAtTest_dRep_char
-- name    : GlobalTheory.TypeAtTest.dRep_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:55.639752+00:00
-- url     : https://prove2.me/theorems/77647bde-31c4-5da9-ba24-bef4282dd918
-- title:
--   Type At Test: d Rep char
-- statement:
--   The Type At Test construction uses the d Rep char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/IsTypeAtCentral.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/IsTypeAtCentral.lean#L16-L38

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_2d.hex_e6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_NoncompactGapAtLeastRange
import Definitions.hex_82.hex_e1.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsTypeAtCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.TypeAtTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.TypeAtTest.dRep_char (m : ℤ) (θ : ℝ) (w : ℂ) :
    dRep (n := 1) (fun g => (g 0 0 ^ m) • ContinuousLinearMap.id ℂ ℂ) (diagonal fun _ => (θ : ℂ) * Complex.I) w =
      ((m : ℂ) * θ * Complex.I) * w := by sorry
