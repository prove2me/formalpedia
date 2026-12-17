-- Prove2me | Theorems.hex_6c.hex_c7.Thm_Young_Hybrid_norm_eFac_sub_one_le
-- name    : Young.Hybrid.norm_eFac_sub_one_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:35.111547+00:00
-- url     : https://prove2.me/theorems/6cc74a48-cfec-5ef2-848e-03ed439dd1ec
-- title:
--   Lemma norm_eFac_sub_one_le (module ZSeries)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_eFac_sub_one_le {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hs : ε ≤ s.re) :
--       ‖eFac p s - 1‖ ≤ 2 * (p : ℝ) ^ (-1 - ε)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_deltaLoc_inv_le`, `Young.Hybrid.norm_eProd_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L83-L94

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_eFac_sub_one_le {p : ℕ} (hp : p.Prime) {s : ℂ} {ε : ℝ} (hs : ε ≤ s.re) :
    ‖eFac p s - 1‖ ≤ 2 * (p : ℝ) ^ (-1 - ε) := by sorry
