-- Prove2me | Theorems.hex_94.hex_6f.Thm_Young_Hybrid_norm_L0_strip
-- name    : Young.Hybrid.norm_L0_strip
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:37:24.495775+00:00
-- url     : https://prove2.me/theorems/946f475a-b3d5-5dd5-8acc-9454e5acd746
-- title:
--   L(2 - 2s, chi0) on the strip, away from the real axis
-- statement:
--   $L(2 - 2s, \chi _0)$ on the strip, away from the real axis.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualShift.lean#L128-L159

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_L0_strip (M : ℕ) [NeZero M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 1 → 1 ≤ |s.im| →
      ‖DirichletCharacter.LFunctionTrivChar M (2 * (1 - s))‖ ≤ C * (1 + |s.im|) ^ 2 := by sorry
