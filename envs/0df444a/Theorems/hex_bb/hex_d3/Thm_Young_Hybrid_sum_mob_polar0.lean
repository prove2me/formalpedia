-- Prove2me | Theorems.hex_bb.hex_d3.Thm_Young_Hybrid_sum_mob_polar0
-- name    : Young.Hybrid.sum_mob_polar0
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:45:57.650248+00:00
-- url     : https://prove2.me/theorems/bbd3e2c4-f50e-5aa6-8383-e6280edddd5b
-- title:
--   The polar terms recombine
-- statement:
--   **The polar terms recombine**: $Σ_{t_1,t_2} c(t_1,t_2) P(N/(g_1g_2), x) = w̃(1/2) (N/x)^{1/2} \prod  (1 - 1/p)/2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairSplit.lean#L297-L345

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
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.sum_mob_polar0 {q M : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ} (hN : 0 < N)
    {x : ℕ} (hx : 0 < x) :
    ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) x =
      gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
        (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2 := by sorry
