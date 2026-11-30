-- Prove2me | Theorems.hex_c4.hex_2f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p008_b081
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p008_b081
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:36:36.016967+00:00
-- url     : https://prove2.me/theorems/c42fd338-241c-457c-86d4-f3ab312df0ab
-- title:
--   Hlawka repeated profile 8, finite certificate block 82
-- statement:
--   For p in [5,41/8], the canonical charts whose indices lie in [243,246) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p008_b081 (p : ℝ) (hpa : (5 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ))
    (c : Fin 323) (hlo : 243 ≤ c.val) (hhi : c.val < 246)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4693/2500 : ℝ) (1059/625 : ℝ) (80273/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
