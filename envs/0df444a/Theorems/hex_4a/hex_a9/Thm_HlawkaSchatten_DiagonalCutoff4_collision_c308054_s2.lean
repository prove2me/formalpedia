-- Prove2me | Theorems.hex_4a.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308054_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308054_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:22:37.607774+00:00
-- url     : https://prove2.me/theorems/4aa99507-c513-4a9f-bfb7-f6fa86eca56d
-- title:
--   Hlawka collision chart 308055, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[17/4,69/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308054_s2 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev1 : (0 : ℝ) ≤ ((77337/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(77337/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(82057/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(82057/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-67921/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-67921/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((31263/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(31263/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(33131/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(33131/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-6607/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-6607/12500 : ℝ)*X 1 2) := by sorry
