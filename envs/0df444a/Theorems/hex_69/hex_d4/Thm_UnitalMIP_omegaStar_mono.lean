-- Prove2me | Theorems.hex_69.hex_d4.Thm_UnitalMIP_omegaStar_mono
-- name    : UnitalMIP.omegaStar_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:31:48.752279+00:00
-- url     : https://prove2.me/theorems/69d41884-4140-5fc9-a7a0-79d67a44c906
-- title:
--   Lemma `UnitalMIP.omegaStar_mono`
-- statement:
--   The Lean lemma `UnitalMIP.omegaStar_mono`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   omegaStar G ≤ omegaStar H
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.omegaStar_mono {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G H : MIPRE.Game X Y A B)
    (hμ : ∀ x y, G.μ x y = H.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → H.D x y a b = true) : omegaStar G ≤ omegaStar H := by sorry
