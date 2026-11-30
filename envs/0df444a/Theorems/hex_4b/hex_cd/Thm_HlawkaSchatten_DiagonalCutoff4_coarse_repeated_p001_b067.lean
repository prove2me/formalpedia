-- Prove2me | Theorems.hex_4b.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b067
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b067
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:23:36.928234+00:00
-- url     : https://prove2.me/theorems/4bcda18d-5cd1-4306-b356-372711e750ef
-- title:
--   Hlawka repeated profile 1, finite certificate block 68
-- statement:
--   For p in [33/8,17/4], the canonical charts whose indices lie in [184,186) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b067 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (c : Fin 323) (hlo : 184 ≤ c.val) (hhi : c.val < 186)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
