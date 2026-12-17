-- Prove2me | Theorems.hex_5f.hex_4c.Thm_UpperTheory_TorsionCardinalitySetup_card_tors
-- name    : UpperTheory.TorsionCardinalitySetup.card_tors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:21:23.327484+00:00
-- url     : https://prove2.me/theorems/5f4cbc8d-edf5-56cf-b498-6f697d371137
-- title:
--   Torsion Cardinality Setup: card tors
-- statement:
--   The Torsion Cardinality Setup construction uses the card tors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L17-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L17-L59

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_TorsRecov_card_tors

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

theorem UpperTheory.TorsionCardinalitySetup.card_tors (𝔴 : Ideal R) [h𝔴 : 𝔴.IsMaximal] (s : R) (hs : s ∉ 𝔴)
    (kill : ∀ y ∈ 𝔴, ∀ t : Q, (s * y) • t = 0) :
    Nat.card {t : Q // ∀ y ∈ 𝔴, y • t = 0} = Nat.card (Q ⧸ (𝔴 • ⊤ : Submodule R Q)) := by sorry
