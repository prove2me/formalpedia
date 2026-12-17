-- Prove2me | Theorems.hex_c7.hex_e5.Thm_Young_Hybrid_norm_dd_term_le
-- name    : Young.Hybrid.norm_dd_term_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:07.569646+00:00
-- url     : https://prove2.me/theorems/c7e55bc7-758c-533d-becb-99b7b7a40aff
-- title:
--   Lemma norm_dd_term_le (module LFunGrowth)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem norm_dd_term_le {N : ℕ} {MT : ℝ} (hT : ∀ n, ‖pT f N n‖ ≤ MT) {z : ℂ} {δ R : ℝ}
--       (hδ : 0 < δ) (hz1 : -1 + δ ≤ z.re) (hzR : ‖z‖ ≤ R) (n : ℕ) :
--       ‖pT f N n * dd z n‖ ≤ MT * (R * (R + 1)) * (n : ℝ) ^ (-1 - δ)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.periodic_growth_prime`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L270-L288

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.norm_dd_term_le {N : ℕ} {MT : ℝ} (hT : ∀ n, ‖pT f N n‖ ≤ MT) {z : ℂ} {δ R : ℝ}
    (hδ : 0 < δ) (hz1 : -1 + δ ≤ z.re) (hzR : ‖z‖ ≤ R) (n : ℕ) :
    ‖pT f N n * dd z n‖ ≤ MT * (R * (R + 1)) * (n : ℝ) ^ (-1 - δ) := by sorry
