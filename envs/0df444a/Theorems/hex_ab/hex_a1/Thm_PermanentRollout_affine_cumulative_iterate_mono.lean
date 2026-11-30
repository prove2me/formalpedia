-- Prove2me | Theorems.hex_ab.hex_a1.Thm_PermanentRollout_affine_cumulative_iterate_mono
-- name    : PermanentRollout.affine_cumulative_iterate_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.782607+00:00
-- url     : https://prove2.me/theorems/aba1dd02-a80f-4438-8bbc-1bf2dbf0e9bf
-- title:
--   PermanentRollout.affine_cumulative_iterate_mono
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

theorem PermanentRollout.affine_cumulative_iterate_mono
    {H K : ℕ → ℕ} (h : ∀ m, H m ≤ K m)
    (j M : ℕ) :
    (affineCumulative^[j]) H M ≤ (affineCumulative^[j]) K M := by sorry
