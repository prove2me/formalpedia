-- Prove2me | Theorems.hex_4a.hex_34.Thm_GlobalTheory_Harm_colDerM_X_yVar
-- name    : GlobalTheory.Harm.colDerM_X_yVar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:04:19.007945+00:00
-- url     : https://prove2.me/theorems/4a34f97b-1628-4294-a87b-5f00471f1a44
-- title:
--   Harm: col Der M X y Var
-- statement:
--   The Harm construction uses the col Der M X y Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L20-L23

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

theorem GlobalTheory.Harm.colDerM_X_yVar (t t' : T) (X : Matrix κ κ R) (b : Fin q) (j : κ) :
    colDerM (p := p) t X (MvPolynomial.X (yVar t' b j)) =
      if t' = t then -yForm t b (fun r => X r j) else 0 := by sorry
