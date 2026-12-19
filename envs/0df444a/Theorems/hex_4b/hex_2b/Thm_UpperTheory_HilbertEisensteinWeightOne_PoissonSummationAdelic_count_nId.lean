-- Prove2me | Theorems.hex_4b.hex_2b.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_count_nId
-- name    : UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.count_nId
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:54:36.002118+00:00
-- url     : https://prove2.me/theorems/4b2b451f-665a-5fab-bc6f-fdb9d5c8da10
-- title:
--   Poisson Summation Adelic: count n Id
-- statement:
--   The Poisson Summation Adelic construction uses the count n Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PoissonSummationHolds.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PoissonSummationHolds.lean#L20-L25

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_13.hex_39.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IsProbabilityMeasureComplexPart
import Definitions.hex_3e.hex_3b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ToRHomeomorphMixedSpace
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_49.hex_50.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PoissonSummationHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f7.hex_b8.Thm_Formalism_L2_Ker_Nbr_count
import Theorems.hex_b2.hex_5f.Thm_Formalism_L2_SG_Pf_Cnt_StabilizerQuotient_count
import Theorems.hex_23.hex_78.Thm_Formalism_L2_Th1_F_EvenThetaIsogeny_count
import Theorems.hex_c5.hex_b8.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_count
import Theorems.hex_03.hex_43.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_count
import Theorems.hex_02.hex_de.Thm_PI_WeylForKWork_DimensionInduction_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open NumberField.mixedEmbedding MeasureTheory GroundTheory.Global GroundTheory.Automorphic.Adele2 UpperTheory.V.Sd UpperTheory.V.Published
open scoped Matrix Classical NumberField.AdeleRing nonZeroDivisors
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.count_nId {c : HeightOneSpectrum (𝓞 F) → ℕ} (hc : {w | c w ≠ 0}.Finite)
    (w : HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F w ((nId c : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = c w := by sorry
