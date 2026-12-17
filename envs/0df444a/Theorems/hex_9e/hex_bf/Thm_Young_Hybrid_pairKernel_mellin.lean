-- Prove2me | Theorems.hex_9e.hex_bf.Thm_Young_Hybrid_pairKernel_mellin
-- name    : Young.Hybrid.pairKernel_mellin
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:23.403484+00:00
-- url     : https://prove2.me/theorems/9ebf0a04-fdd0-5c31-86af-77bcb10e0e84
-- title:
--   Mellin form of the pair kernel
-- statement:
--   **Mellin form of the pair kernel.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `FEPair`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/FEPair.lean#L83-L103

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

theorem Young.Hybrid.pairKernel_mellin {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {N : ℝ}
    (hN : 0 < N) :
    pairKernel χ u N = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((2 : ℝ) + t * I) *
      (N : ℂ) ^ ((2 : ℝ) + t * I) *
        (χ.LFunction ((2 : ℝ) + t * I - (u : ℂ) * I) *
          χ⁻¹.LFunction ((2 : ℝ) + t * I + (u : ℂ) * I)) := by sorry
