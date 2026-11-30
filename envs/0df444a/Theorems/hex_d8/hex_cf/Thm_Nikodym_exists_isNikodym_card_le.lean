-- Prove2me | Theorems.hex_d8.hex_cf.Thm_Nikodym_exists_isNikodym_card_le
-- name    : Nikodym.exists_isNikodym_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:31:44.092702+00:00
-- url     : https://prove2.me/theorems/d8cf8a9c-da97-5fbd-8b3d-9c063f0fe238
-- title:
--   Nikodym: exists is Nikodym card le
-- statement:
--   **Upper bound** (construction).  For `d ≥ 2` and `ε > 0`, every finite field `F` of
--   sufficiently large prime cardinality `q` contains a Nikodym set `N ⊆ F^d` with
--   `|N| ≤ q ^ d - q ^ (d - 2 ^ (1 - d) - ε)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L60-L66
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L60-L66

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
import Definitions.hex_f1.hex_5e.Def_Nikodym_Main
set_option autoImplicit true
open Real
open Nikodym
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

theorem Nikodym.exists_isNikodym_card_le (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      (Fintype.card F).Prime → q₀ ≤ Fintype.card F →
        ∃ N : Finset (Fin d → F), IsNikodym N ∧
          (N.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d -
            (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ)) - ε) := by sorry
