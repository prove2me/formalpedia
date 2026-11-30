-- Prove2me | Theorems.hex_7f.hex_e4.Thm_GlobalTheory_IrreducibleUnitaryDensity_incl_apply
-- name    : GlobalTheory.IrreducibleUnitaryDensity.incl_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:03:33.114535+00:00
-- url     : https://prove2.me/theorems/7fe42ce7-283b-466e-94af-ee2b4d97a4fa
-- title:
--   Irreducible Unitary Density: incl apply
-- statement:
--   The Irreducible Unitary Density construction uses the incl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L22-L23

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

theorem GlobalTheory.IrreducibleUnitaryDensity.incl_apply (j : Fin n) (x : H) (i : Fin n) :
    (incl j x : PiLp 2 (fun _ : Fin n => H)) i = (Pi.single j x : Fin n → H) i := by sorry
