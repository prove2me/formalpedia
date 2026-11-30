-- Prove2me | Theorems.hex_ce.hex_33.Thm_PermanentRollout_affine_total_degree_filtered_piece_mono
-- name    : PermanentRollout.affine_total_degree_filtered_piece_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.782607+00:00
-- url     : https://prove2.me/theorems/ce331be4-0e38-4c9f-a488-82ee4b242307
-- title:
--   PermanentRollout.affine_total_degree_filtered_piece_mono
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators Topology Pointwise
open Filter Asymptotics
attribute [local instance] MvPolynomial.gradedAlgebra

theorem PermanentRollout.affine_total_degree_filtered_piece_mono
    {ι : Type*} (I : Ideal (MvPolynomial ι ℂ))
    {m n : ℕ} (h : m ≤ n) :
    affineTotalDegreeFilteredPiece I m ≤
      affineTotalDegreeFilteredPiece I n := by sorry
