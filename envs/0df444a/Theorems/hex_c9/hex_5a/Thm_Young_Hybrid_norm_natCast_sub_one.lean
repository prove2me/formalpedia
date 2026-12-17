-- Prove2me | Theorems.hex_c9.hex_5a.Thm_Young_Hybrid_norm_natCast_sub_one
-- name    : Young.Hybrid.norm_natCast_sub_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:25.515701+00:00
-- url     : https://prove2.me/theorems/c95a27a6-a245-5973-b373-19aefc15007c
-- title:
--   Lemma norm_natCast_sub_one (module ZSeries)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_natCast_sub_one {p : ℕ} (hp : p.Prime) : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1
--   ```
--
--   It is used in the proofs of `Young.Hybrid.div_totient_le_rpow`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L73-L76

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_natCast_sub_one {p : ℕ} (hp : p.Prime) : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by sorry
