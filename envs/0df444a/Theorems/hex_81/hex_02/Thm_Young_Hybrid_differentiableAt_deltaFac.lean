-- Prove2me | Theorems.hex_81.hex_02.Thm_Young_Hybrid_differentiableAt_deltaFac
-- name    : Young.Hybrid.differentiableAt_deltaFac
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:31.001475+00:00
-- url     : https://prove2.me/theorems/810257b9-5543-5acb-af94-4ce0f34b1bf6
-- title:
--   Lemma differentiableAt_deltaFac (module ZSeries)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem differentiableAt_deltaFac (c d : ℕ) {s : ℂ} (hs : 0 < s.re) :
--       DifferentiableAt ℂ (deltaFac c d) s
--   ```
--
--   It is used in the proofs of `Young.Hybrid.differentiableAt_zCont`, `Young.Hybrid.mellin_shift_zCont`, `Young.Hybrid.tendsto_zCont_residue`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L397-L407

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.differentiableAt_deltaFac (c d : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (deltaFac c d) s := by sorry
