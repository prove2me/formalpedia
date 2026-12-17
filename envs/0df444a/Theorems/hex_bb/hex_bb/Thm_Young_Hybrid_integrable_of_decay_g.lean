-- Prove2me | Theorems.hex_bb.hex_bb.Thm_Young_Hybrid_integrable_of_decay_g
-- name    : Young.Hybrid.integrable_of_decay_g
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:16.729711+00:00
-- url     : https://prove2.me/theorems/bbbb5fed-96c4-58c8-8060-4a117ccf7595
-- title:
--   Lemma integrable_of_decay_g (module GaussShift)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   open MeasureTheory Filter Set in
--   theorem integrable_of_decay_g {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
--       (h : ∀ y, ‖g y‖ * (1 + |y|) ^ p ≤ K) : Integrable g
--   ```
--
--   It is used in the proofs of `Young.Hybrid.integrable_gwM_mul`, `Young.Hybrid.integrable_norm_gwM_pow`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussShift.lean#L22-L33

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open MeasureTheory Set Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Filter Set

theorem Young.Hybrid.integrable_of_decay_g {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ y, ‖g y‖ * (1 + |y|) ^ p ≤ K) : Integrable g := by sorry
