-- Prove2me | Theorems.hex_a1.hex_06.Thm_Young_Hybrid_dual_expand
-- name    : Young.Hybrid.dual_expand
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:12.870498+00:00
-- url     : https://prove2.me/theorems/a1062431-bfe0-5815-b09e-909e0c73682d
-- title:
--   The dual expansion of the pair kernel
-- statement:
--   **The dual expansion of the pair kernel** (off the diagonal).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualExpand`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualExpand.lean#L257-L305

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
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

theorem Young.Hybrid.dual_expand {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {χs : DirichletCharacter ℂ q}
    (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑' c : CopPair, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
        (1 / (2 * Real.pi) * ∫ t : ℝ, gwM (((-ε : ℝ) : ℂ) + t * I) *
          (dualFac q M χs u N (((-ε : ℝ) : ℂ) + t * I) *
            (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-(1 - (((-ε : ℝ) : ℂ) + t * I))))) := by sorry
