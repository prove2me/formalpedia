-- Prove2me | Theorems.hex_51.hex_70.Thm_Young_Hybrid_norm_gammaFac_strip
-- name    : Young.Hybrid.norm_gammaFac_strip
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:37:18.744013+00:00
-- url     : https://prove2.me/theorems/51706737-c549-5060-ad95-60f414dd1965
-- title:
--   Gamma_{1-s}(u) on the strip eps <= Re (1 - s) <= 3/2
-- statement:
--   $\gamma _{1-s}(u)$ on the strip $\varepsilon  \le  Re (1 - s) \le  3/2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualShift.lean#L89-L126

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

theorem Young.Hybrid.norm_gammaFac_strip {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℂ) (u : ℝ), -1 / 2 ≤ s.re → s.re ≤ 1 - ε →
      ‖gammaFac (1 - s) u‖ ≤ C * (1 + |u|) ^ 2 * (1 + |s.im|) ^ 2 := by sorry
