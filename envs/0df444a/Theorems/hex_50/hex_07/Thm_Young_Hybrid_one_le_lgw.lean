-- Prove2me | Theorems.hex_50.hex_07.Thm_Young_Hybrid_one_le_lgw
-- name    : Young.Hybrid.one_le_lgw
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:24.294687+00:00
-- url     : https://prove2.me/theorems/5007f684-015f-54e5-adfb-4cf7a9377aa8
-- title:
--   Lemma one_le_lgw (module GaussWeight)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem one_le_lgw {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) : 1 ≤ lgw x
--   ```
--
--   It is used in the proofs of `Young.Hybrid.trunc_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussWeight`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussWeight.lean#L39-L48

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.one_le_lgw {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) : 1 ≤ lgw x := by sorry
