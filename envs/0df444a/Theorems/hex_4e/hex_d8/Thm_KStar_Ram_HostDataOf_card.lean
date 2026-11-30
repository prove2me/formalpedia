-- Prove2me | Theorems.hex_4e.hex_d8.Thm_KStar_Ram_HostDataOf_card
-- name    : KStar.Ram.HostDataOf.card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:27:26.479683+00:00
-- url     : https://prove2.me/theorems/4ed8e2c3-5c72-5605-b9af-85b36bc2619f
-- title:
--   Host Data Of: card
-- statement:
--   The Host Data Of construction uses the card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ConductorDvdFieldConductorOfMem.lean#L138-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/ConductorDvdFieldConductorOfMem.lean#L138-L208

import Definitions.hex_1b.hex_86.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ExistsHostDataWild
import Definitions.hex_e8.hex_5c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_HostDegree
import Definitions.hex_ba.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ConductorDvdFieldConductorOfMem
import Theorems.hex_72.hex_a6.Thm_KStar_Ram_HostData_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] {n d q₁ : ℕ} {ch ps : DirichletCharacter ℂ N}
  {Y : Subgroup (DirichletCharacter ℂ N)}

theorem KStar.Ram.HostDataOf.card (h : HostDataOf n d q₁ ch ps Y) :
    Disjoint (Subgroup.closure ({ch, ps} : Set (DirichletCharacter ℂ N))) (realCycSup n Y) ∧
      ∃ s o : ℕ, Nat.card ↥(evenPart (condDvd N (4 * n)) ⊓ Y) = 2 ^ s ∧
        s ≤ (fieldCond Y).factorization 2 - 2 ∧ Nat.card Y = 2 ^ s * o ∧
        (evenPart (condDvd N (4 * n))).relIndex (realCycSup n Y) = o ∧
        Nat.card (realCycSup n Y) = n * o ∧
        Nat.card (hostCharsOf n ch ps Y) = 4 * n * o ∧
        Nat.card (evenPart (hostCharsOf n ch ps Y)) = 2 * n * o ∧
        8 ∣ Nat.card (evenPart (hostCharsOf n ch ps Y)) ∧
        o ≤ Nat.card Y ∧ Nat.card Y ≤ Nat.totient (fieldCond Y) := by sorry
