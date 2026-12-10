-- Prove2me | Theorems.hex_c9.hex_77.Thm_UnitalMIP_tensorPow_conjTranspose
-- name    : UnitalMIP.tensorPow_conjTranspose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:35:09.630541+00:00
-- url     : https://prove2.me/theorems/c9777db0-7ff9-5fdb-847d-7c8f56d363eb
-- title:
--   Lemma `UnitalMIP.tensorPow_conjTranspose`
-- statement:
--   The Lean lemma `UnitalMIP.tensorPow_conjTranspose`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   (tensorPow ψ n)ᴴ = tensorPow ψᴴ n
-- source:
--   arXiv:2609.39318, Section 2 -- tensor-power identities for states and for the maximally entangled operator.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder

theorem UnitalMIP.tensorPow_conjTranspose {dA dB : Type}
    (ψ : Matrix (dA × dB) (dA × dB) ℂ) (n : ℕ) : (tensorPow ψ n)ᴴ = tensorPow ψᴴ n := by sorry
