-- Prove2me | Theorems.hex_95.hex_a3.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_measurable_column_weight
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.measurable_column_weight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:46:45.990423+00:00
-- url     : https://prove2.me/theorems/95a362de-0312-5871-8191-5c175f769de2
-- title:
--   Eisenstein Smoothness: measurable column weight
-- statement:
--   The Eisenstein Smoothness construction uses the measurable column weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/AestronglyMeasurableColumnWeight.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/AestronglyMeasurableColumnWeight.lean#L111-L113

import Definitions.hex_77.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_RightBilinearApply
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_eb.hex_d3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AestronglyMeasurableColumnWeight
import Theorems.hex_84.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_w2
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix SchwartzMap ContDiff
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.measurable_column_weight (g : GA F 2) : Measurable (w2 (F := F) g) := by sorry
