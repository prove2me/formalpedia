-- Prove2me | Theorems.hex_5c.hex_7a.Thm_Nikodym_exists_isNikodym_card_le_aux
-- name    : Nikodym.exists_isNikodym_card_le_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:28:24.696292+00:00
-- url     : https://prove2.me/theorems/5c7aca6b-726d-5ad4-bc0f-43f26f395dc9
-- title:
--   Nikodym: exists is Nikodym card le aux
-- statement:
--   Blueprint M02 (the final theorem, construction side). For `d ≥ 2` and `ε > 0`, every finite
--   field `F` of sufficiently large prime cardinality `q` contains a Nikodym set `N ⊆ F^d` with
--   `|N| ≤ q ^ d - q ^ (d - 2 ^ (1 - d) - ε)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Main.lean#L59-L137
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Main.lean#L59-L137

import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.exists_isNikodym_card_le_aux {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F],
      (Fintype.card F).Prime → q₀ ≤ Fintype.card F →
        ∃ N : Finset (Fin d → F), IsNikodym N ∧
          (N.card : ℝ) ≤ (Fintype.card F : ℝ) ^ d -
            (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ)) - ε) := by sorry
