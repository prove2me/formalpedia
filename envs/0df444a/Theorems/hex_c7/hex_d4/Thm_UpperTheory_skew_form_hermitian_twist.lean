-- Prove2me | Theorems.hex_c7.hex_d4.Thm_UpperTheory_skew_form_hermitian_twist
-- name    : UpperTheory.skew_form_hermitian_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:52:29.492521+00:00
-- url     : https://prove2.me/theorems/c7d4b82e-58c6-57ab-808e-8f924cbc3eea
-- title:
--   Upper Theory: skew form hermitian twist
-- statement:
--   The Upper Theory construction uses the skew form hermitian twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SkewFormHermitianTwist.lean#L85-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SkewFormHermitianTwist.lean#L85-L137

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_fc.hex_84.Def_Development_AutomorphicArithmetic_DivisorFrames_SkewFormHermitianTwist
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf

theorem UpperTheory.skew_form_hermitian_twist :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (x y : Fin n → E) (x' y' : Fin d → E),
        form σ X.J x y = 1 → form σ W.J x' y' = 1 →
        (∀ a, σ (σ a) = a) ∧ W.J.det ≠ 0 ∧ ∃ l : E, l * σ l = 1 ∧ ∀ w w', form σ W.J w w' = l * σ (form σ W.J w' w) := by sorry
