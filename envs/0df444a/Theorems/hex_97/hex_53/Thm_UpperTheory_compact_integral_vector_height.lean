-- Prove2me | Theorems.hex_97.hex_53.Thm_UpperTheory_compact_integral_vector_height
-- name    : UpperTheory.compact_integral_vector_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:53:26.741672+00:00
-- url     : https://prove2.me/theorems/97535e9c-ba6e-5d31-b074-95641c8cba0a
-- title:
--   Upper Theory: compact integral vector height
-- statement:
--   The Upper Theory construction uses the compact integral vector height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CompactIntegralVectorHeight.lean#L87-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CompactIntegralVectorHeight.lean#L87-L109

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_30.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_CompactIntegralVectorHeight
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

theorem UpperTheory.compact_integral_vector_height :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d : ℕ) (C : Set (Fin d → AE F E)), IsCompact C → ∃ (m : ℕ) (c : ℝ), 0 < m ∧
        ∀ (w : Fin d → E) (t : (AE F E)ˣ), t.1 • incV F w ∈ C → ∃ ξ : Eˣ, (∀ i, IsIntegral ℤ ((m : E) * ((ξ : E) * w i))) ∧
          (absE F E t : ℝ) * (∑ i, ∑ φ : E →+* ℂ, ‖φ ((ξ : E) * w i)‖) ^ Module.finrank ℚ E ≤ c := by sorry
