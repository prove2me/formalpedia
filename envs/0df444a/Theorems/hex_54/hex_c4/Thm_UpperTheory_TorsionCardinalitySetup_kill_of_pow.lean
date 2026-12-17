-- Prove2me | Theorems.hex_54.hex_c4.Thm_UpperTheory_TorsionCardinalitySetup_kill_of_pow
-- name    : UpperTheory.TorsionCardinalitySetup.kill_of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:32.943951+00:00
-- url     : https://prove2.me/theorems/54c4dd4a-b7f9-5f4b-9d10-d863b74090ab
-- title:
--   Torsion Cardinality Setup: kill of pow
-- statement:
--   The Torsion Cardinality Setup construction uses the kill of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L61-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L61-L90

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q]

theorem UpperTheory.TorsionCardinalitySetup.kill_of_pow [IsDedekindDomain R] [IsNoetherian R Q] (𝔴 𝔟 : Ideal R) [h𝔴 : 𝔴.IsMaximal] (h𝔟 : 𝔟 ≠ ⊥) (s : R) (hs : s ∉ 𝔴)
    (kill : ∀ y ∈ 𝔴, ∀ t : Q, (s * y) • t = 0)
    (other : ∀ 𝔞 : Ideal R, 𝔞 ⊔ 𝔴 = ⊤ → 𝔟 ≤ 𝔞 → (𝔞 • ⊤ : Submodule R Q) = ⊤)
    (t : Q) (ht : ∀ b ∈ 𝔟, b • t = 0) : ∀ y ∈ 𝔴, y • t = 0 := by sorry
