-- Prove2me | Theorems.hex_b8.hex_7e.Thm_Young_Hybrid_eFac_ne_zero
-- name    : Young.Hybrid.eFac_ne_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:42.404587+00:00
-- url     : https://prove2.me/theorems/b87e5daf-5ff7-5070-9c6b-b3d56e05447c
-- title:
--   Lemma eFac_ne_zero (module ZSeries)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem eFac_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : eFac p s ≠ 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.differentiableAt_deltaFac`, `Young.Hybrid.differentiableAt_nuFac`, `Young.Hybrid.local_factor_eq`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L113-L117

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.eFac_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : eFac p s ≠ 0 := by sorry
