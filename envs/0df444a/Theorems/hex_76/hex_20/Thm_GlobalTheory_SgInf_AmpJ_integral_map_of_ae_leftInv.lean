-- Prove2me | Theorems.hex_76.hex_20.Thm_GlobalTheory_SgInf_AmpJ_integral_map_of_ae_leftInv
-- name    : GlobalTheory.SgInf.AmpJ.integral_map_of_ae_leftInv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:00:24.302136+00:00
-- url     : https://prove2.me/theorems/7620ca77-fe44-580c-b4ad-11f621dbd003
-- title:
--   Amp J: integral map of ae left Inv
-- statement:
--   The Amp J construction uses the integral map of ae left Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean#L12-L32

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.AmpJ

theorem GlobalTheory.SgInf.AmpJ.integral_map_of_ae_leftInv {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {g : X → Y} {r : Y → X}
    (hg : Measurable g) (hr : Measurable r) (hrg : ∀ᵐ x ∂μ, r (g x) = x) (f : Y → E) :
    ∫ y, f y ∂(μ.map g) = ∫ x, f (g x) ∂μ := by sorry
