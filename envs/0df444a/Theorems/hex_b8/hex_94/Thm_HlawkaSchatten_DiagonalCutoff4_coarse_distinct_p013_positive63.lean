-- Prove2me | Theorems.hex_b8.hex_94.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p013_positive63
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p013_positive63
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:51:43.461434+00:00
-- url     : https://prove2.me/theorems/b8941d11-4eba-4318-915d-3e8be53bca99
-- title:
--   Hlawka positive chart 63, profile 13, has tails at most two fifths
-- statement:
--   For p in [73/16,37/8], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p013_positive63 (p : ℝ) (hpa : (73/16 : ℝ) ≤ p) (hpb : p ≤ (37/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (169487/100000 : ℝ) (176973/100000 : ℝ) (78599/100000 : ℝ) X (distinctOrders 63) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
