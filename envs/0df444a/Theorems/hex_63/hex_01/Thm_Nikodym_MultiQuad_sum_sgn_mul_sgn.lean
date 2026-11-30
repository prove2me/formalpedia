-- Prove2me | Theorems.hex_63.hex_01.Thm_Nikodym_MultiQuad_sum_sgn_mul_sgn
-- name    : Nikodym.MultiQuad.sum_sgn_mul_sgn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:09:08.042135+00:00
-- url     : https://prove2.me/theorems/63010233-3ac0-5e58-b049-1bc5f305f97d
-- title:
--   Multi Quad: sum sgn mul sgn
-- statement:
--   Blueprint K03: character orthogonality `∑ ε, ε_S ε_T = 2 ^ m [S = T]`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L135-L139
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Basis.lean#L135-L139

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.sum_sgn_mul_sgn (S T : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, sgn ε S * sgn ε T = if S = T then 2 ^ m else 0 := by sorry
