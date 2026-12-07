-- Prove2me | Theorems.hex_4e.hex_1c.Thm_UpperTheory_exists_witt_partner
-- name    : UpperTheory.exists_witt_partner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:23.775417+00:00
-- url     : https://prove2.me/theorems/4e1cd210-3ab3-559b-894a-c19dfd725917
-- title:
--   Upper Theory: exists witt partner
-- statement:
--   The Upper Theory construction uses the exists witt partner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsWittPartner.lean#L132-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsWittPartner.lean#L132-L165

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_a7.hex_52.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsWittPartner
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

theorem UpperTheory.exists_witt_partner :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ) (J : Matrix (Fin d) (Fin d) E) (l : E), (∀ a, σ (σ a) = a) → J.det ≠ 0 → l * σ l = 1 →
        (∀ w w', form σ J w w' = l * σ (form σ J w' w)) → ∀ x : Fin d → E, x ≠ 0 → form σ J x x = 0 →
        ∃ γ, IsWitt (σ := σ) (J := J) x γ := by sorry
