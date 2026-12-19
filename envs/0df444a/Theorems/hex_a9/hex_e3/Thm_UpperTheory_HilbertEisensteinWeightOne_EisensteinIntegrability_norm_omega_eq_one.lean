-- Prove2me | Theorems.hex_a9.hex_e3.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinIntegrability_norm_omega_eq_one
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability.norm_omega_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T19:17:40.729434+00:00
-- url     : https://prove2.me/theorems/a9e3eb2e-83a0-549b-b194-13846cb3fa15
-- title:
--   Eisenstein Integrability: norm omega eq one
-- statement:
--   The Eisenstein Integrability construction uses the norm omega eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/InvMulVecScalarMul.lean#L187-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/InvMulVecScalarMul.lean#L187-L192

import Definitions.hex_45.hex_24.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContinuousPInfApply
import Definitions.hex_08.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContinuousPInfCoord
import Definitions.hex_aa.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleSectionMul
import Definitions.hex_d9.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_InvMulVecScalarMul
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
open scoped Matrix SchwartzMap nonZeroDivisors Classical Pointwise
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published NumberField.mixedEmbedding
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability.norm_omega_eq_one {ω : HChar F} (hω : IsOfFinOrder ω) (x : Ideles F) : ‖((ω.1 x : ℂˣ) : ℂ)‖ = 1 := by sorry
