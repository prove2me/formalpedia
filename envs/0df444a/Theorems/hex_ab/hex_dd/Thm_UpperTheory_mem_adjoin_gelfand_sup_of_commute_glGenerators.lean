-- Prove2me | Theorems.hex_ab.hex_dd.Thm_UpperTheory_mem_adjoin_gelfand_sup_of_commute_glGenerators
-- name    : UpperTheory.mem_adjoin_gelfand_sup_of_commute_glGenerators
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:19:21.658601+00:00
-- url     : https://prove2.me/theorems/abddd3d4-0c6c-5d83-a85e-4fafd5a8a8c6
-- title:
--   Upper Theory: mem adjoin gelfand sup of commute gl Generators
-- statement:
--   The Upper Theory construction uses the mem adjoin gelfand sup of commute gl Generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/MemAdjoinGelfandSupOfCommuteGlGenerators.lean#L260-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/MemAdjoinGelfandSupOfCommuteGlGenerators.lean#L260-L263

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_b5.hex_14.Def_Development_AutomorphicArithmetic_DivisorFrames_MemAdjoinGelfandSupOfCommuteGlGenerators
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL GlobalTheory.TorFin

theorem UpperTheory.mem_adjoin_gelfand_sup_of_commute_glGenerators :
    ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (X : Fin n → Fin n → A), GlRel X → ∀ B : Subalgebra ℂ A, (∀ b ∈ B, ∀ i j, X i j * b = b * X i j) → ∀ z ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => X p.1 p.2) ⊔ B, (∀ i j, X i j * z = z * X i j) → z ∈ Algebra.adjoin ℂ (Set.range (GlobalTheory.SmoothForms.gelfA X)) ⊔ B := by sorry
