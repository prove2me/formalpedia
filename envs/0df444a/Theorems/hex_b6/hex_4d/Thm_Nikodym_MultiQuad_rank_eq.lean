-- Prove2me | Theorems.hex_b6.hex_4d.Thm_Nikodym_MultiQuad_rank_eq
-- name    : Nikodym.MultiQuad.rank_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:15:37.891114+00:00
-- url     : https://prove2.me/theorems/b64dcbf8-a91b-567c-98a1-7a8e2b709624
-- title:
--   Multi Quad: rank eq
-- statement:
--   Blueprint K06: the number of sign embeddings is `2 ^ m`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L48-L49
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L48-L49

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
set_option autoImplicit true
open Nikodym Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.rank_eq : Fintype.card (Fin m → ℤˣ) = 2 ^ m := by sorry
