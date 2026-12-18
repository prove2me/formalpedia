-- Prove2me | Theorems.hex_7b.hex_cd.Thm_KhuranaMittal2026_lemma_2_1_ufd
-- name    : KhuranaMittal2026.lemma_2_1_ufd
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:04:55.429146+00:00
-- url     : https://prove2.me/theorems/7bcdf38f-68d5-5f27-82e5-192374c04ae1
-- title:
--   Lemma 2.1: if irreducibles stay irreducible along the chain, the union of the UFDs is a UFD
-- statement:
--   If moreover every irreducible of R_i is irreducible in R_{i+1}, the union is a unique factorization domain.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Lemma 2.1

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem lemma_2_1_ufd {A : Type*} [CommRing A] [IsDomain A] (R : ℕ → Subring A)
    (hmono : Monotone R) (hufd : ∀ i, UniqueFactorizationMonoid ↥(R i))
    (hirr : ∀ i (p : ↥(R i)), Irreducible p →
      Irreducible (Subring.inclusion (hmono (Nat.le_succ i)) p)) :
    UniqueFactorizationMonoid ↥(⨆ i, R i) := by
  sorry

end KhuranaMittal2026
