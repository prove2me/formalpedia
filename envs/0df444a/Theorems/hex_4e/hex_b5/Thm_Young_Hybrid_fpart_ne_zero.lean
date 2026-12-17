-- Prove2me | Theorems.hex_4e.hex_b5.Thm_Young_Hybrid_fpart_ne_zero
-- name    : Young.Hybrid.fpart_ne_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:16.491288+00:00
-- url     : https://prove2.me/theorems/4eb5a252-e8b2-5b4a-9b6d-4b3db50851f5
-- title:
--   Lemma fpart_ne_zero (module QSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem fpart_ne_zero (n : ℕ) (S : ℕ → Prop) : fpart n S ≠ 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.outer_mul`, `Young.Hybrid.qM_ne_zero`, `Young.Hybrid.qP_ne_zero`, `Young.Hybrid.qR_ne_zero`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `QSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/QSplit.lean#L42-L49

import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.fpart_ne_zero (n : ℕ) (S : ℕ → Prop) : fpart n S ≠ 0 := by sorry
