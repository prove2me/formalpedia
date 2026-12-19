-- Prove2me | Theorems.hex_94.hex_4f.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L7_norm_unit
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7.norm_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T14:43:31.31028+00:00
-- url     : https://prove2.me/theorems/944fad28-8507-5d61-8727-647144fbd460
-- title:
--   L7: norm unit
-- statement:
--   The L7 construction uses the norm unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/IdeleModuleFiniteEmbeddingUnit.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/IdeleModuleFiniteEmbeddingUnit.lean#L46-L53

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_e9.hex_5b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleFiniteEmbeddingUnit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5c.hex_54.Thm_Formalism_MainNotions_BridgeLemVR_norm_unit
import Theorems.hex_d6.hex_4e.Thm_Formalism_MainNotions_ExistsIdealDenominator_norm_unit
import Theorems.hex_68.hex_90.Thm_GlobalTheory_BetaAdd_norm_unit
import Theorems.hex_d8.hex_90.Thm_GlobalTheory_CoefEmbed_norm_unit
import Theorems.hex_bf.hex_08.Thm_GlobalTheory_DatUniq_norm_unit
import Theorems.hex_9a.hex_cd.Thm_GlobalTheory_Ex_IntVal_norm_unit
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_PeriodBalance_norm_unit
import Theorems.hex_48.hex_ba.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_norm_unit
import Theorems.hex_66.hex_53.Thm_GlobalTheory_UnitTheta_norm_unit
import Theorems.hex_43.hex_14.Thm_GlobalTheory_ZH_GeoModel_norm_unit
import Theorems.hex_24.hex_65.Thm_GlobalTheory_ZH_PsiForm_norm_unit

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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7.norm_unit (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ) (hx : IsUnitAt w x) :
    ‖(x : w.adicCompletion F)‖ = 1 := by sorry
