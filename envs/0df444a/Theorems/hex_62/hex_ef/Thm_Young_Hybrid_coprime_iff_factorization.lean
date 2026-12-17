-- Prove2me | Theorems.hex_62.hex_ef.Thm_Young_Hybrid_coprime_iff_factorization
-- name    : Young.Hybrid.coprime_iff_factorization
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:55.732097+00:00
-- url     : https://prove2.me/theorems/62ef5c3a-a44c-5ff4-b80b-800f34b28658
-- title:
--   Lemma coprime_iff_factorization (module QSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem coprime_iff_factorization {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
--       Nat.Coprime a b ↔ ∀ p, a.factorization p = 0 ∨ b.factorization p = 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.coprime_outer_R`, `Young.Hybrid.coprime_outer_R_prime`, `Young.Hybrid.outer_mul`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L51-L66

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.coprime_iff_factorization {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.Coprime a b ↔ ∀ p, a.factorization p = 0 ∨ b.factorization p = 0 := by sorry
