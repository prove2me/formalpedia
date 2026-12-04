-- Prove2me | Theorems.hex_98.hex_44.Thm_Gp91_GlobalTheory_CoefDecay_sum_mem
-- name    : Gp91.GlobalTheory.CoefDecay.sum_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T04:05:10.471264+00:00
-- url     : https://prove2.me/theorems/9844a070-860a-5cdf-b04b-1eb06fb80fe5
-- title:
--   Coef Decay: sum mem
-- statement:
--   The Coef Decay construction uses the sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselPeriodAdjointPair.lean#L46-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/BesselPeriodAdjointPair.lean#L46-L64

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CkOnInCCCongrOnGroup
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_0a.hex_a5.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_MatrixCoefficientSmoothDerivativesStatement
import Definitions.hex_a3.hex_45.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_MatrixCoefficientDecayStatement
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_98.hex_dc.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselPeriodAdjointPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory
open Gp91.GlobalTheory.CoefDecay
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Gp91.GlobalTheory.CoefDecay.sum_mem {ι : Type} (A : ℝ) (f : ι → B.Mat k r → E) (t : Finset ι)
    (hf : ∀ i ∈ t, B.CkOn ⊤ (B.GV k r) (f i) ∧ ∀ m : ℕ, B.InCC A m (f i)) :
    B.CkOn ⊤ (B.GV k r) (∑ i ∈ t, f i) ∧ ∀ m : ℕ, B.InCC A m (∑ i ∈ t, f i) := by sorry
