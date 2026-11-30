-- Prove2me | Theorems.hex_b6.hex_39.Thm_N4Code_lin_lambda_diff_y3y5
-- name    : N4Code.lin_lambda_diff_y3y5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:21.69018+00:00
-- url     : https://prove2.me/theorems/b639c9ed-e352-5e96-bcdd-4160ced368de
-- title:
--   N4 Code: lin lambda diff y3y5
-- statement:
--   λ_{C'} − λ_C equals a weighted sum over Y3 (closer) and Y5 (farther).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4677-L4781
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean#L4677-L4781

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000

theorem N4Code.lin_lambda_diff_y3y5 {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) (ε : ℝ) :
    lambda C' ε - lambda C ε =
      (1 / 4 : ℝ) *
        ((∑ y ∈ Finset.univ.filter (linY3 C t),
            (weight n ε (dCode C y - 1) - weight n ε (dCode C y))) +
         (∑ y ∈ Finset.univ.filter (linY5 C t),
            (weight n ε (dCode C y + 1) - weight n ε (dCode C y)))) := by sorry
