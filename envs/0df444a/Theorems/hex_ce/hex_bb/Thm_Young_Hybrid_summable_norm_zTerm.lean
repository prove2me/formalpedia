-- Prove2me | Theorems.hex_ce.hex_bb.Thm_Young_Hybrid_summable_norm_zTerm
-- name    : Young.Hybrid.summable_norm_zTerm
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:45.437943+00:00
-- url     : https://prove2.me/theorems/cebb6d54-a395-50c7-8d3f-1dc5f22f97be
-- title:
--   Lemma summable_norm_zTerm (module ZSeries)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem summable_norm_zTerm {c d : ℕ} {s : ℂ} (hs : 1 < s.re) :
--       Summable fun n ↦ ‖zTerm c d s n‖
--   ```
--
--   It is used in the proofs of `Young.Hybrid.mellin_shift_zCont`, `Young.Hybrid.tsum_zTerm_prime_pow`, `Young.Hybrid.zSeries_hasSum`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L253-L270

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.summable_norm_zTerm {c d : ℕ} {s : ℂ} (hs : 1 < s.re) :
    Summable fun n ↦ ‖zTerm c d s n‖ := by sorry
