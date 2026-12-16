-- Prove2me | Theorems.hex_d9.hex_9f.Thm_GlobalTheory_T_hasHartogsPropertyHeightOnePrimes_of_flat
-- name    : GlobalTheory.T.hasHartogsPropertyHeightOnePrimes_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:02:59.834496+00:00
-- url     : https://prove2.me/theorems/d99f4609-4e48-5b8a-b642-4daba6fa96a9
-- title:
--   T: has Hartogs Property Height One Primes of flat
-- statement:
--   The T construction uses the has Hartogs Property Height One Primes of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHartogsPropertyHeightOnePrimesOfFlatStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasHartogsPropertyHeightOnePrimesOfFlatStatement.lean#L9-L11

import Mathlib
import Definitions.hex_3b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHartogsPropertyHeightOnePrimesOfFlat
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_95.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStalkIdealOfCodimOne
import Definitions.hex_82.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasHartogsPropertyHeightOnePrimesOfFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasHartogsPropertyHeightOnePrimes_of_flat : ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (B : Type) [CommRing B] [Algebra A B] [Module.Flat A B], GlobalTheory.GoodEtale.Hart A B B := by sorry
