-- Prove2me | Theorems.hex_b5.hex_58.Thm_Young_Hybrid_pairKernel_shift
-- name    : Young.Hybrid.pairKernel_shift
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:07.102486+00:00
-- url     : https://prove2.me/theorems/b558497d-8fec-50ce-ab77-981ac24c494b
-- title:
--   Off the diagonal the pair kernel lives on Re s = -eps
-- statement:
--   **Off the diagonal the pair kernel lives on $Re s = -\varepsilon $.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `FEPair`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/FEPair.lean#L125-L155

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

theorem Young.Hybrid.pairKernel_shift {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (hχ : χ ≠ 1) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel χ u N = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((-ε : ℝ) + t * I) *
      (N : ℂ) ^ ((-ε : ℝ) + t * I) *
        (χ.LFunction ((-ε : ℝ) + t * I - (u : ℂ) * I) *
          χ⁻¹.LFunction ((-ε : ℝ) + t * I + (u : ℂ) * I)) := by sorry
