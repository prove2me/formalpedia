-- Prove2me | Theorems.hex_c4.hex_84.Thm_AdaptiveRefresh_Main_RAMImplementation_forestLeafTablesCode_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.forestLeafTablesCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:20:18.896871+00:00
-- url     : https://prove2.me/theorems/c48414ca-8c7b-56d5-b382-0f1f5a0fb178
-- title:
--   forestLeafTablesCode_correct
-- statement:
--   The leaf-table initialization fills the two index arrays and preserves memory outside them.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.forestLeafTablesCode_correct (s : ArithmeticState) (len width leaf dense : ℕ)
    (hlen : len ≤ width) (hsep : leaf + 2 * width ≤ dense)
    (hp : s.pc = 0) (hh : s.halted = false)
    (h133 : s.nr 133 = 1) (h112 : s.nr 112 = len) (h113 : s.nr 113 = width)
    (h117 : s.nr 117 = leaf) (h121 : s.nr 121 = dense) :
    let t := (arithmeticStep forestLeafTablesCode)^[8 * len + 2] s
    t.pc = 9 ∧ t.halted = false ∧ t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ r, r ≠ 150 → r ≠ 154 → r ≠ 155 → t.nr r = s.nr r) ∧
      (∀ j < len, t.nm (leaf + (width + j)) = j ∧ t.nm (dense + j) = width + j) ∧
      ∀ x, (x < leaf + width ∨ leaf + width + len ≤ x) →
        (x < dense ∨ dense + len ≤ x) → t.nm x = s.nm x := by sorry
