-- Prove2me | Theorems.hex_b8.hex_0b.Thm_UnitalMIP_eprValue_le_omegaStar
-- name    : UnitalMIP.eprValue_le_omegaStar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-09T21:48:18.879307+00:00
-- url     : https://prove2.me/theorems/b80bc58d-9a66-5746-a2b0-54ec8991d1c3
-- title:
--   The tensor-product value of a game is at most its commuting-operator value
-- statement:
--   For every nonlocal game $G$ with finite question and answer alphabets, the value achieved against shared maximally entangled states with tensor-product (EPR) strategies is at most the value achieved by commuting-operator strategies:
--   $$\\omega^*(G)\\ \\ge\\ \\omega^*_{\\mathrm{EPR}}(G).$$
--
--   Both values are suprema of the same winning probability over two classes of strategies, and the EPR class — measure both sides on a maximally entangled state with tensor-product measurements — is contained in the commuting class, so the supremum over the larger class is at least as large. The statement is the trivial half of $\\mathrm{MIP}^* = \\mathrm{RE}$'s synchronisation of the two values; the converse is the hard theorem.
-- source:
--   Dong, Jiang, Qin, Yao, Zhou, A Dichotomy for MIP* in the Presence of Unital Noise, arXiv:2609.39318, Section 2 (definitions of omegaStar and eprValue); the inequality is the elementary containment of strategy classes.

import Mathlib
import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

theorem UnitalMIP.eprValue_le_omegaStar {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) :
    UnitalMIP.eprValue G ≤ UnitalMIP.omegaStar G := by sorry
