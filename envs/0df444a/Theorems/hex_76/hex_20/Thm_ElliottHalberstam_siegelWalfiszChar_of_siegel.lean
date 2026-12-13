-- Prove2me | Theorems.hex_76.hex_20.Thm_ElliottHalberstam_siegelWalfiszChar_of_siegel
-- name    : ElliottHalberstam.siegelWalfiszChar_of_siegel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:38.500413+00:00
-- url     : https://prove2.me/theorems/7620bc5e-9865-5357-ba2a-a7d749f87b59
-- title:
--   Siegel's theorem implies Siegel–Walfisz for character sums
-- statement:
--   Assume Siegel's theorem. Then for every $A > 0$ there is $C > 0$ such that for all real $x > 2$, all $q \ge 1$ with $q \le (\log x)^A$ and every non-principal Dirichlet character $\chi$ modulo $q$,
--   $$\Big|\sum_{n \le x} \Lambda(n)\chi(n)\Big| \le \frac{C x}{(\log x)^A}.$$
--
--   _Role:_ the character-sum form of the Siegel–Walfisz theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfiszChar.lean#L51-L246

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.siegelWalfiszChar_of_siegel (hS : SiegelStatement) : SiegelWalfiszCharStatement := by sorry
