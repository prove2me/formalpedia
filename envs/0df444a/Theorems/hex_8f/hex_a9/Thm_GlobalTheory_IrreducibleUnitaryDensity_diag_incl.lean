-- Prove2me | Theorems.hex_8f.hex_a9.Thm_GlobalTheory_IrreducibleUnitaryDensity_diag_incl
-- name    : GlobalTheory.IrreducibleUnitaryDensity.diag_incl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:03:43.432898+00:00
-- url     : https://prove2.me/theorems/8fa98436-03a0-4bf9-9e80-ada637944ef2
-- title:
--   Irreducible Unitary Density: diag incl
-- statement:
--   The Irreducible Unitary Density construction uses the diag incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleUnitaryVectorDensity.lean#L25-L31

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

theorem GlobalTheory.IrreducibleUnitaryDensity.diag_incl (T : H →L[ℂ] H) (j : Fin n) (x : H) :
    diag n T (incl j x) = incl j (T x) := by sorry
