-- Prove2me | Theorems.hex_91.hex_43.Thm_GlobalTheory_IrreducibleUnitaryDensity_comm_diag
-- name    : GlobalTheory.IrreducibleUnitaryDensity.comm_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:08:38.120422+00:00
-- url     : https://prove2.me/theorems/9143f9ae-d0f9-43b8-a01c-b494c73dc0e7
-- title:
--   Irreducible Unitary Density: comm diag
-- statement:
--   The Irreducible Unitary Density construction uses the comm diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L37-L44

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

theorem GlobalTheory.IrreducibleUnitaryDensity.comm_diag (P : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
    (c : Fin n → Fin n → ℂ) (hc : ∀ i j x, P (incl j x) i = c i j • x) (T : H →L[ℂ] H)
    (x : PiLp 2 (fun _ : Fin n => H)) : P (diag n T x) = diag n T (P x) := by sorry
