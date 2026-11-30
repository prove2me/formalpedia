-- Prove2me | Theorems.hex_7b.hex_68.Thm_PermanentRollout_freeAffineCircuitSquareFamily_span_range
-- name    : PermanentRollout.freeAffineCircuitSquareFamily_span_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/7b68ed02-38aa-45c3-a5eb-d3d35459b28f
-- title:
--   PermanentRollout.freeAffineCircuitSquareFamily_span_range
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
noncomputable section

theorem PermanentRollout.freeAffineCircuitSquareFamily_span_range
    {k : ℕ} (circuit : FreeAffineCircuit (Fin k))
    (output : Fin k → FreeAffineForm (Fin k)) (target : Fin k → ℂ) :
    Ideal.span (Set.range
      (freeAffineCircuitSquareFamily circuit output target)) =
      affineTriangularInstructionIdeal
        (fun j : Fin circuit.program.length =>
          freeAffineInstructionRhs
            (n := circuit.program.length) (circuit.program.get j)) ⊔
      affineGateRawOutputIdeal
        (fun i : Fin k =>
          freeAffineExtendedForm
            (n := circuit.program.length) (output i)) target := by sorry
