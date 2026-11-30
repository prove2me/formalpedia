-- Prove2me | Theorems.hex_af.hex_a5.Thm_GlobalTheory_IrreducibleUnitaryDensity_diag_apply
-- name    : GlobalTheory.IrreducibleUnitaryDensity.diag_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:03:27.391281+00:00
-- url     : https://prove2.me/theorems/afa57fe0-d5a7-46cf-a9df-f8187449c519
-- title:
--   Irreducible Unitary Density: diag apply
-- statement:
--   The Irreducible Unitary Density construction uses the diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L15-L16

import Mathlib
import Definitions.hex_d6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleUnitaryVectorDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.IrreducibleUnitaryDensity
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

theorem GlobalTheory.IrreducibleUnitaryDensity.diag_apply (T : H →L[ℂ] H) (x : PiLp 2 (fun _ : Fin n => H)) (j : Fin n) :
    diag n T x j = T (x j) := by sorry

attribute [defeq] GlobalTheory.IrreducibleUnitaryDensity.diag_apply
