-- Prove2me | Theorems.hex_9c.hex_54.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinCentralCharacter_eisInt_mul_diag
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter.eisInt_mul_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:59:20.33249+00:00
-- url     : https://prove2.me/theorems/9c54f730-deef-561d-ab14-146271c9f205
-- title:
--   Eisenstein Central Character: eis Int mul diag
-- statement:
--   The Eisenstein Central Character construction uses the eis Int mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CentralCharacterHolds.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CentralCharacterHolds.lean#L47-L57

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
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
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne
open UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter.eisInt_mul_diag [IsTotallyReal F] (ω : HChar F) (Ψ : (Fin 2 → Ad F) → ℂ) (g : GA F 2) (t : {r : ℝ // 0 < r})
    (u : normOneSubgroup F) (k : Fˣ) :
    eisInt ω Ψ g t (u * diagonalToNormOne F k) = eisInt ω Ψ g t u := by sorry
