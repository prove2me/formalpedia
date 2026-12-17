-- Prove2me | Theorems.hex_a6.hex_6b.Thm_Young_Hybrid_dual_shift_gen
-- name    : Young.Hybrid.dual_shift_gen
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:43:47.178066+00:00
-- url     : https://prove2.me/theorems/a66b761c-f375-53df-96ca-5ba212e583ad
-- title:
--   Shifting a dual weight past s = 1/2
-- statement:
--   **Shifting a dual weight past $s = 1/2$**, for any factor $H$ holomorphic on $Re s < 1$ and bounded on the strip.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualMobius`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualMobius.lean#L126-L233

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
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

set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.dual_shift_gen {q M : ℕ} [NeZero q] [NeZero M] {H : ℂ → ℂ}
    (hHd : DifferentiableOn ℂ H lowerHP) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {BH : ℝ}
    (hHb : ∀ s : ℂ, -ε ≤ s.re → s.re ≤ 1 - ε → ‖H s‖ ≤ BH) (u : ℝ) {N : ℝ}
    (hN : 0 < N) {x : ℕ} (hx : 0 < x) :
    (∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
        (dualFacH q M H u N (((-ε : ℝ) : ℂ) + t * I) *
          (x : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) =
      2 * Real.pi * (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          H (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
        ∫ t : ℝ, gwM (((1 - ε : ℝ) : ℂ) + t * I) *
          (dualFacH q M H u N (((1 - ε : ℝ) : ℂ) + t * I) *
            (x : ℂ) ^ (-(1 - (((1 - ε : ℝ) : ℂ) + t * I)))) := by sorry
