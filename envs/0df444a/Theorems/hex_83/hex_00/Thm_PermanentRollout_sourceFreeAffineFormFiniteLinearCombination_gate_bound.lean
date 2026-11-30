-- Prove2me | Theorems.hex_83.hex_00.Thm_PermanentRollout_sourceFreeAffineFormFiniteLinearCombination_gate_bound
-- name    : PermanentRollout.sourceFreeAffineFormFiniteLinearCombination_gate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:39.904517+00:00
-- url     : https://prove2.me/theorems/8300ed06-16dd-4d85-9824-a218d4fbab86
-- title:
--   PermanentRollout.sourceFreeAffineFormFiniteLinearCombination_gate_bound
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

theorem PermanentRollout.sourceFreeAffineFormFiniteLinearCombination_gate_bound
    {ι α : Type*} [Fintype α]
    (coefficient : α → ℂ) (form : α → FreeAffineForm ι)
    (bound : ℕ)
    (hform : ∀ j i, (form j).gateCoefficients i ≠ 0 → i < bound) :
    ∀ i,
      (sourceFreeAffineFormFiniteLinearCombination coefficient form).gateCoefficients i ≠ 0 →
        i < bound := by sorry
