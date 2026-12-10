-- Prove2me | Theorems.hex_67.hex_11.Thm_UnitalMIP_trace_reindex_eq
-- name    : UnitalMIP.trace_reindex_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:32:34.356293+00:00
-- url     : https://prove2.me/theorems/6711a41b-49da-50dd-9dbb-ba79011e0ffe
-- title:
--   Lemma `UnitalMIP.trace_reindex_eq`
-- statement:
--   The Lean lemma `UnitalMIP.trace_reindex_eq`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   Matrix.trace (Matrix.reindex e e M) = Matrix.trace M
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.trace_reindex_eq {d d' : Type} [Fintype d] [Fintype d']
    (e : d ≃ d') (M : Matrix d d ℂ) : Matrix.trace (Matrix.reindex e e M) = Matrix.trace M := by sorry
