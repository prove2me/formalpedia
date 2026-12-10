-- Prove2me | Theorems.hex_72.hex_69.Thm_UnitalMIP_tensorPow_posSemidef
-- name    : UnitalMIP.tensorPow_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:31:48.879252+00:00
-- url     : https://prove2.me/theorems/7269f99b-9bc8-5fa2-87a3-986bdac7ba31
-- title:
--   Lemma `UnitalMIP.tensorPow_posSemidef`
-- statement:
--   The Lean lemma `UnitalMIP.tensorPow_posSemidef`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   (tensorPow ψ n).PosSemidef
-- source:
--   arXiv:2609.39318, Section 2 -- tensor-power identities for states and for the maximally entangled operator.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder

theorem UnitalMIP.tensorPow_posSemidef {dA dB : Type} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {ψ : Matrix (dA × dB) (dA × dB) ℂ}
    (hψ : ψ.PosSemidef) (n : ℕ) : (tensorPow ψ n).PosSemidef := by sorry
