-- Prove2me | Theorems.hex_b4.hex_a5.Thm_UnitalMIP_omegaStar_nonneg
-- name    : UnitalMIP.omegaStar_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:31:48.683342+00:00
-- url     : https://prove2.me/theorems/b4a516df-5f43-5bfd-bd21-8bcbbc6e6052
-- title:
--   Lemma `UnitalMIP.omegaStar_nonneg`
-- statement:
--   The Lean lemma `UnitalMIP.omegaStar_nonneg`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   0 ≤ omegaStar G
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.omegaStar_nonneg {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : 0 ≤ omegaStar G := by sorry
