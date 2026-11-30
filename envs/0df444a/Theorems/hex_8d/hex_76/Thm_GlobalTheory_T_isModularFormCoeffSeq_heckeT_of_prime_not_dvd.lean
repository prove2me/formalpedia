-- Prove2me | Theorems.hex_8d.hex_76.Thm_GlobalTheory_T_isModularFormCoeffSeq_heckeT_of_prime_not_dvd
-- name    : GlobalTheory.T.isModularFormCoeffSeq_heckeT_of_prime_not_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:08:48.292988+00:00
-- url     : https://prove2.me/theorems/8d76a46d-5f25-5fc7-ab3b-730c670dd9bd
-- title:
--   T: is Modular Form Coeff Seq hecke T of prime not dvd
-- statement:
--   The T construction uses the is Modular Form Coeff Seq hecke T of prime not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsModularFormCoeffSeqHeckeTOfPrimeNotDvdStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsModularFormCoeffSeqHeckeTOfPrimeNotDvdStatement.lean#L9-L10

import Mathlib
import Definitions.hex_36.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeTOfPrimeNotDvd
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_2c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeTOfPrimeNotDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isModularFormCoeffSeq_heckeT_of_prime_not_dvd : ∀ (k L N q : ℕ) (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ), 1 ≤ k → N ∣ L → q.Prime → ¬ q ∣ L → MF k L (ch ε) a → MF k L (ch ε) (To k (ch ε q) q a) := by sorry
