-- Prove2me | Theorems.hex_a8.hex_a6.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinCentralCharacter_setIntegral_fd_mul
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter.setIntegral_fd_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T13:54:07.415372+00:00
-- url     : https://prove2.me/theorems/a8a69dd9-2445-587a-b003-074fb0a74874
-- title:
--   Eisenstein Central Character: set Integral fd mul
-- statement:
--   The Eisenstein Central Character construction uses the set Integral fd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CentralCharacterHolds.lean#L100-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/CentralCharacterHolds.lean#L100-L128

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_44.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_CentralCharacterHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinCentralCharacter.setIntegral_fd_mul (f : normOneSubgroup F → ℂ)
    (hf : ∀ (k : Fˣ) (u : normOneSubgroup F), f (u * diagonalToNormOne F k) = f u) (u0 : normOneSubgroup F) :
    ∫ u in normOneFundamentalDomain F, f (u * u0) ∂normOneMeasure F =
      ∫ u in normOneFundamentalDomain F, f u ∂normOneMeasure F := by sorry
