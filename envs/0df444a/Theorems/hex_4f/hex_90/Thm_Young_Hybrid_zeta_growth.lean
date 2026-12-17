-- Prove2me | Theorems.hex_4f.hex_90.Thm_Young_Hybrid_zeta_growth
-- name    : Young.Hybrid.zeta_growth
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.559134+00:00
-- url     : https://prove2.me/theorems/4f905869-c52d-5f09-90ed-6fde8ce902ab
-- title:
--   Polynomial growth of zeta
-- statement:
--   **Polynomial growth of $\zeta $**: $|\zeta (s)| \le  C (1 + |s|)^2 + 1/|s - 1|$ on $Re s \ge  -1/2$, $s \ne  1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L465-L506

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.zeta_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹ := by sorry
