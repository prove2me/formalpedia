-- Prove2me | Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
-- name    : Young.Hybrid.eulerFac_ne_zero
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:59.232805+00:00
-- url     : https://prove2.me/theorems/a8b5e29a-56d3-5cb7-913f-0a660fcf8d05
-- title:
--   Lemma eulerFac_ne_zero (module FEPair)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem eulerFac_ne_zero {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
--       eulerFac M χs w ≠ 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.dualFac_expand`, `Young.Hybrid.pair_fe`, `Young.Hybrid.sum_mob_polar0`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `FEPair`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/FEPair.lean#L163-L176

import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.eulerFac_ne_zero {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
    eulerFac M χs w ≠ 0 := by sorry
