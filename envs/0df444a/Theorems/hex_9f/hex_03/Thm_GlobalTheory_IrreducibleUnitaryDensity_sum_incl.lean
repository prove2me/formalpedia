-- Prove2me | Theorems.hex_9f.hex_03.Thm_GlobalTheory_IrreducibleUnitaryDensity_sum_incl
-- name    : GlobalTheory.IrreducibleUnitaryDensity.sum_incl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:08:47.195358+00:00
-- url     : https://prove2.me/theorems/9f030153-ffdd-43f8-adfa-87d94dae89d4
-- title:
--   Irreducible Unitary Density: sum incl
-- statement:
--   The Irreducible Unitary Density construction uses the sum incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L33-L35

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

theorem GlobalTheory.IrreducibleUnitaryDensity.sum_incl (x : PiLp 2 (fun _ : Fin n => H)) : ∑ j, incl j (x j) = x := by sorry
