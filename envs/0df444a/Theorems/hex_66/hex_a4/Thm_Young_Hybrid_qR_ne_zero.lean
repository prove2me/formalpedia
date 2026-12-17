-- Prove2me | Theorems.hex_66.hex_a4.Thm_Young_Hybrid_qR_ne_zero
-- name    : Young.Hybrid.qR_ne_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:51.92751+00:00
-- url     : https://prove2.me/theorems/66a49c80-608b-51e2-8f46-82596a9da707
-- title:
--   Lemma qR_ne_zero (module QSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem qR_ne_zero (q₁ q₂ : ℕ) : qR q₁ q₂ ≠ 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.coprime_outer_R`, `Young.Hybrid.coprime_outer_R_prime`, `Young.Hybrid.pairs_bound`, `Young.Hybrid.sum_pairs_lemma411`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L110-L110

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.qR_ne_zero (q₁ q₂ : ℕ) : qR q₁ q₂ ≠ 0 := by sorry
