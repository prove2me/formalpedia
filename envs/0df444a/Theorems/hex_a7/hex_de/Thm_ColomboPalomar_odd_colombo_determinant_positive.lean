-- Prove2me | Theorems.hex_a7.hex_de.Thm_ColomboPalomar_odd_colombo_determinant_positive
-- name    : ColomboPalomar.odd_colombo_determinant_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:52:00.176528+00:00
-- url     : https://prove2.me/theorems/a7de912c-02da-47a0-a708-2a39aba9255a
-- title:
--   Colombo Palomar: odd colombo determinant positive
-- statement:
--   The Colombo Palomar construction uses the odd colombo determinant positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/Solution.lean#L14-L19
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/Solution.lean#L14-L19

import Definitions.hex_f1.hex_6f.Def_ColomboGeneralK2_OddMainTheorem
import Definitions.hex_46.hex_27.Def_ColomboGeneralK2_Solution
import Theorems.hex_7b.hex_40.Thm_ColomboGeneralK2_Odd_odd_colombo_determinant_positive

set_option autoImplicit true
open ColomboPalomar

theorem ColomboPalomar.odd_colombo_determinant_positive {m r : Nat}
    {x : Fin (2 * m) → Real}
    (hm : 0 < m) (hmr : m - 1 ≤ r) (hx : StrictMono x) :
    0 < Matrix.det
      (fun i j : Fin (2 * m) ↦ (x j - x i) ^ (2 * r + 1)) := by sorry
