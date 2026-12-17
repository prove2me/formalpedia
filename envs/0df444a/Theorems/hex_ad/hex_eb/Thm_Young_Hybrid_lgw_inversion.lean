-- Prove2me | Theorems.hex_ad.hex_eb.Thm_Young_Hybrid_lgw_inversion
-- name    : Young.Hybrid.lgw_inversion
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:07.660513+00:00
-- url     : https://prove2.me/theorems/adeb71e2-017d-5daf-b612-d90d0c07c529
-- title:
--   Mellin inversion for the Gaussian-log weight
-- statement:
--   **Mellin inversion for the Gaussian-log weight**: for $y > 0$ and every $\sigma $, $w(y) = (1/2\pi ) \int  w̃(\sigma  + it) y^{-(\sigma  + it)} dt$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussWeight`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussWeight.lean#L68-L111

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.lgw_inversion {y : ℝ} (hy : 0 < y) (σ : ℝ) :
    (lgw y : ℂ) = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM (σ + t * I) * (y : ℂ) ^ (-(σ + t * I)) := by sorry
