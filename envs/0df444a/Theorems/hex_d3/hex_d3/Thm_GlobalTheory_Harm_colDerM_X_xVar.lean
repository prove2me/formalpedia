-- Prove2me | Theorems.hex_d3.hex_d3.Thm_GlobalTheory_Harm_colDerM_X_xVar
-- name    : GlobalTheory.Harm.colDerM_X_xVar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:03:59.859212+00:00
-- url     : https://prove2.me/theorems/d3d3400b-080b-4486-995f-857dde633482
-- title:
--   Harm: col Der M X x Var
-- statement:
--   The Harm construction uses the col Der M X x Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L16-L18

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]

theorem GlobalTheory.Harm.colDerM_X_xVar (t t' : T) (X : Matrix κ κ R) (a : Fin p) (j : κ) :
    colDerM (q := q) t X (MvPolynomial.X (xVar t' a j)) = if t' = t then xForm t a (X j) else 0 := by sorry
