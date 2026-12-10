-- Prove2me | Theorems.hex_8c.hex_f4.Thm_UnitalMIP_eprValue_le_one
-- name    : UnitalMIP.eprValue_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:35:09.638397+00:00
-- url     : https://prove2.me/theorems/8cf47969-4b82-5465-bd6b-a6ebe3428305
-- title:
--   Lemma `UnitalMIP.eprValue_le_one`
-- statement:
--   The Lean lemma `UnitalMIP.eprValue_le_one`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   eprValue G ≤ 1
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.eprValue_le_one {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : eprValue G ≤ 1 := by sorry
