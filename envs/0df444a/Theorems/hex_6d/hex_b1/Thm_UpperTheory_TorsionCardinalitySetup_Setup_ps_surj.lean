-- Prove2me | Theorems.hex_6d.hex_b1.Thm_UpperTheory_TorsionCardinalitySetup_Setup_ps_surj
-- name    : UpperTheory.TorsionCardinalitySetup.Setup.ps_surj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:02:26.003418+00:00
-- url     : https://prove2.me/theorems/6db1fb26-920f-5b0a-b7f4-e80aa6f8294e
-- title:
--   Setup: ps surj
-- statement:
--   The Setup construction uses the ps surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L155-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L155-L173

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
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
variable {R La V P : Type} [CommRing R] [AddCommGroup La] [Module R La] [AddCommGroup V] [Module R V] [Group P]
variable {Λ : Submodule R V} {ι : La →ₗ[R] V} {H₀ U U' J : V →ₗ[R] V} {M : ℕ}

theorem UpperTheory.TorsionCardinalitySetup.Setup.ps_surj (S : Setup Λ ι H₀ U U' J M) : Function.Surjective (Ps Λ ι H₀ J) := by sorry
