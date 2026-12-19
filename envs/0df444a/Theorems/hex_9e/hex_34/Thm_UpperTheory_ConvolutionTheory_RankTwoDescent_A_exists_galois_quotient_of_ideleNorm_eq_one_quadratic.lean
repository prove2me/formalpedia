-- Prove2me | Theorems.hex_9e.hex_34.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_A_exists_galois_quotient_of_ideleNorm_eq_one_quadratic
-- name    : UpperTheory.ConvolutionTheory.RankTwoDescent.A.exists_galois_quotient_of_ideleNorm_eq_one_quadratic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:54:08.599659+00:00
-- url     : https://prove2.me/theorems/9e34c90f-0b57-5ef5-a68c-d663ce41bd71
-- title:
--   A: exists galois quotient of idele Norm eq one quadratic
-- statement:
--   The A construction uses the exists galois quotient of idele Norm eq one quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/NormChar.lean#L77-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/CharacterNorms/NormChar.lean#L77-L126

import Definitions.hex_9c.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ConjInv
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NormChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global Formalism.L2.Host
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.A
local notation "𝔸[" K "]" => AdeleRing (𝓞 K) K
variable {E : Type} [Field E] [NumberField E]

theorem UpperTheory.ConvolutionTheory.RankTwoDescent.A.exists_galois_quotient_of_ideleNorm_eq_one_quadratic (hE : Module.finrank ℚ E = 2) (z : IdeleGroup E) (hz : ideleNorm ℚ E z = 1) :
    ∃ (c : E ≃ₐ[ℚ] E) (y : IdeleGroup E), z = y * (c • y)⁻¹ := by sorry
