-- Prove2me | Theorems.hex_bb.hex_2a.Thm_Young_Hybrid_two_rpow_neg_lt_one
-- name    : Young.Hybrid.two_rpow_neg_lt_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:42.440916+00:00
-- url     : https://prove2.me/theorems/bb2ab339-7cb1-59d6-9ff1-16dea1cbfaeb
-- title:
--   Lemma two_rpow_neg_lt_one (module ZSeries)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem two_rpow_neg_lt_one {ε : ℝ} (hε : 0 < ε) : (2 : ℝ) ^ (-ε) < 1
--   ```
--
--   It is used in the proofs of `Young.Hybrid.eFac_ne_zero`, `Young.Hybrid.norm_deltaFac_le`, `Young.Hybrid.norm_deltaLoc_inv_le`, `Young.Hybrid.norm_nuFac_le`, `Young.Hybrid.norm_sepSum_le`, `Young.Hybrid.sum_powerset_norm_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L110-L111

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.two_rpow_neg_lt_one {ε : ℝ} (hε : 0 < ε) : (2 : ℝ) ^ (-ε) < 1 := by sorry
