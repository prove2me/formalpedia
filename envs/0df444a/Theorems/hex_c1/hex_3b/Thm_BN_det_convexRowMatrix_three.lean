-- Prove2me | Theorems.hex_c1.hex_3b.Thm_BN_det_convexRowMatrix_three
-- name    : BN.det_convexRowMatrix_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:07:05.738143+00:00
-- url     : https://prove2.me/theorems/c13b7a3d-b6eb-57f7-930b-3b4a1c44b7a4
-- title:
--   BN: det convex Row Matrix three
-- statement:
--   The BN construction uses the det convex Row Matrix three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L158-L167
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean#L158-L167

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
set_option autoImplicit true
open Function Matrix Set
open BN
variable {f : ℝ → ℝ}

theorem BN.det_convexRowMatrix_three
    (hf : ConvexOn ℝ (Ici (0 : ℝ)) f) {t u v : ℝ}
    (ht : 0 < t) (htu : t ≤ u) (huv : u ≤ v) :
    0 ≤ (row3Triple (f := f) t u v).det := by sorry
