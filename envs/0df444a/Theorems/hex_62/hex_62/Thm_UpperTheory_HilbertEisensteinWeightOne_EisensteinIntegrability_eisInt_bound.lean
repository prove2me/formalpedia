-- Prove2me | Theorems.hex_62.hex_62.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinIntegrability_eisInt_bound
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability.eisInt_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T19:17:39.986297+00:00
-- url     : https://prove2.me/theorems/62628d63-e6ef-5ca4-a988-c3e5742e4d6d
-- title:
--   Eisenstein Integrability: eis Int bound
-- statement:
--   The Eisenstein Integrability construction uses the eis Int bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/InvMulVecScalarMul.lean#L208-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/InvMulVecScalarMul.lean#L208-L278

import Definitions.hex_45.hex_24.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContinuousPInfApply
import Definitions.hex_08.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ContinuousPInfCoord
import Definitions.hex_aa.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleSectionMul
import Definitions.hex_d9.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_InvMulVecScalarMul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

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

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinIntegrability.eisInt_bound (hP : SPois) {ω : HChar F} {c : HeightOneSpectrum (𝓞 F) → ℕ} (H : Hyp ω c)
    {K : Set (GA F 2)} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ g ∈ K, ∀ t : {r : ℝ // 0 < r}, ∀ u ∈ closure (normOneFundamentalDomain F),
      ‖eisInt ω (Phi c) g t u‖ ≤ M * (1 + Real.log t ^ 2)⁻¹ := by sorry
