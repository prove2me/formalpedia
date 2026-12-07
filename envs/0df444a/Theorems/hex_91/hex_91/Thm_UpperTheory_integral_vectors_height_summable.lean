-- Prove2me | Theorems.hex_91.hex_91.Thm_UpperTheory_integral_vectors_height_summable
-- name    : UpperTheory.integral_vectors_height_summable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:56:27.761207+00:00
-- url     : https://prove2.me/theorems/9191d1ca-cc89-5a10-82ab-66ae7b4fa73a
-- title:
--   Upper Theory: integral vectors height summable
-- statement:
--   The Upper Theory construction uses the integral vectors height summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IntegralVectorsHeightSummable.lean#L25-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IntegralVectorsHeightSummable.lean#L25-L76

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_8c.hex_55.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralVectorsHeightSummable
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

theorem UpperTheory.integral_vectors_height_summable :
    ∀ (E : Type) [Field E] [NumberField E] (d : ℕ) (s : ℝ), ((d * Module.finrank ℚ E : ℕ) : ℝ) < s →
        Summable fun v : {v : Fin d → E // ∀ i, IsIntegral ℤ (v i)} => (∑ i, ∑ φ : E →+* ℂ, ‖φ (v.1 i)‖) ^ (-s) := by sorry
