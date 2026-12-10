-- Prove2me | Theorems.hex_d0.hex_a6.Thm_UnitalMIP_omegaStar_bddAbove
-- name    : UnitalMIP.omegaStar_bddAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T09:31:48.793626+00:00
-- url     : https://prove2.me/theorems/d0a6c295-b682-5cef-a7ba-77370f36f30f
-- title:
--   Lemma `UnitalMIP.omegaStar_bddAbove`
-- statement:
--   The Lean lemma `UnitalMIP.omegaStar_bddAbove`, in the vocabulary of the MIP* mission (Dong, Jiang, Qin, Yao, Zhou, arXiv:2609.39318).
--
--   BddAbove {v : ℝ | ∃ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
--         (SA : X → MIPRE.POVM A (Fin dA)) (SB : Y → MIPRE.POVM B (Fin dB)),
--         QAlgorithms.IsDensityMatrix ρ ∧ v = val G ρ (povmMats SA) (povmMats SB)}
-- source:
--   arXiv:2609.39318, Section 2 -- bounds and monotonicity for the game values, and the comparison `eprValue <= omegaStar`.

import Definitions.hex_a1.hex_ab.Def_UnitalMIP_omegaInf

open UnitalMIP
open scoped Matrix MatrixOrder ComplexOrder Kronecker

theorem UnitalMIP.omegaStar_bddAbove {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : MIPRE.Game X Y A B) : BddAbove {v : ℝ | ∃ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (SA : X → MIPRE.POVM A (Fin dA)) (SB : Y → MIPRE.POVM B (Fin dB)),
      QAlgorithms.IsDensityMatrix ρ ∧ v = val G ρ (povmMats SA) (povmMats SB)} := by sorry
