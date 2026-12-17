-- Prove2me | Theorems.hex_a8.hex_c2.Thm_Young_Hybrid_norm_gwM
-- name    : Young.Hybrid.norm_gwM
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:23.014733+00:00
-- url     : https://prove2.me/theorems/a8c26104-c6d9-542a-ba77-49fb54e68279
-- title:
--   Lemma norm_gwM (module GaussWeight)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_gwM (σ t : ℝ) :
--       ‖gwM (σ + t * I)‖ = gwC * Real.sqrt Real.pi * Real.exp ((σ ^ 2 - t ^ 2) / 4)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_gwM_mul_pow_le`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussWeight`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussWeight.lean#L50-L56

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_gwM (σ t : ℝ) :
    ‖gwM (σ + t * I)‖ = gwC * Real.sqrt Real.pi * Real.exp ((σ ^ 2 - t ^ 2) / 4) := by sorry
