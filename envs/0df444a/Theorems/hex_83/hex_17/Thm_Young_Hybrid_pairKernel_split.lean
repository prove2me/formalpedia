-- Prove2me | Theorems.hex_83.hex_17.Thm_Young_Hybrid_pairKernel_split
-- name    : Young.Hybrid.pairKernel_split
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:53.475204+00:00
-- url     : https://prove2.me/theorems/831740f2-723f-5493-b735-c6a2c5b1f154
-- title:
--   The split of an off-diagonal pair kernel
-- statement:
--   **The split of an off-diagonal pair kernel**: the elementary polar term over $ab \le  Y$, plus, for each Möbius piece $(t_1, t_2)$ truncated at $Ys t_1 t_2 \le  Y$, the polar terms between $Ys$ and $Y$, the shifted line $Re s = 1 - \varepsilon $ and the tail.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairSplit.lean#L347-L398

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

theorem Young.Hybrid.pairKernel_split {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    {χs : DirichletCharacter ℂ q} (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {Y : ℝ}
    (Ys : Finset ℕ → Finset ℕ → ℝ) (hY : ∀ t₁ t₂, Ys t₁ t₂ ≤ Y) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑ c ∈ copLe Y, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
          (gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
            (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset, mobCoef χs u t₁ t₂ *
        (-∑ c ∈ copLe Y \ copLe (Ys t₁ t₂), pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
            polar0 M χs u (gN N t₁ t₂) (xc c) +
          ∑ c ∈ copLe (Ys t₁ t₂), pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
            dualW q M χs u (gN N t₁ t₂) (1 - ε) (xc c) +
          ∑' c : CopPair, (if c ∈ copLe (Ys t₁ t₂) then 0 else
            pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
              dualW q M χs u (gN N t₁ t₂) (-ε) (xc c))) := by sorry
