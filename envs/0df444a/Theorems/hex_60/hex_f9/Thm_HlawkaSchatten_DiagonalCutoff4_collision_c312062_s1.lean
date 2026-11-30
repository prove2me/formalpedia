-- Prove2me | Theorems.hex_60.hex_f9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312062_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312062_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:23:38.071989+00:00
-- url     : https://prove2.me/theorems/60f953f2-cf20-4098-8127-9ba581f4747a
-- title:
--   Hlawka collision chart 312063, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[9/2,73/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312062_s1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((21309/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(21309/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(84429/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(84429/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-36901/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-36901/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((16573/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(16573/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(66319/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(66319/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-25603/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-25603/50000 : ℝ)*X 1 2) := by sorry
