-- Prove2me | Theorems.hex_7d.hex_46.Thm_UnitalMIP_eprValue_mono
-- name    : UnitalMIP.eprValue_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:31:48.096921+00:00
-- url     : https://prove2.me/theorems/7d469f08-5d0e-5993-a822-4b9f3c3e4fed
-- title:
--   Lemma `UnitalMIP.eprValue_mono`
-- statement:
--   The Lean lemma `UnitalMIP.eprValue_mono`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   eprValue G ≤ eprValue H
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.eprValue_mono {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G H : MIPRE.Game X Y A B)
    (hμ : ∀ x y, G.μ x y = H.μ x y)
    (hD : ∀ x y a b, G.D x y a b = true → H.D x y a b = true) : eprValue G ≤ eprValue H := by sorry
