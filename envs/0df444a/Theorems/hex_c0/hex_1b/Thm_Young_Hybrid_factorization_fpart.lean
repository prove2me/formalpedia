-- Prove2me | Theorems.hex_c0.hex_1b.Thm_Young_Hybrid_factorization_fpart
-- name    : Young.Hybrid.factorization_fpart
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.702095+00:00
-- url     : https://prove2.me/theorems/c01bbefb-9762-5371-819e-65c0bae5ca15
-- title:
--   Lemma factorization_fpart (module QSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   open scoped Classical in
--   theorem factorization_fpart (n : ℕ) (S : ℕ → Prop) (p : ℕ) :
--       (fpart n S).factorization p = if S p then n.factorization p else 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.fac_qM`, `Young.Hybrid.fac_qO`, `Young.Hybrid.fac_qP`, `Young.Hybrid.fac_qR`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L33-L40

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.factorization_fpart (n : ℕ) (S : ℕ → Prop) (p : ℕ) :
    (fpart n S).factorization p = if S p then n.factorization p else 0 := by sorry
