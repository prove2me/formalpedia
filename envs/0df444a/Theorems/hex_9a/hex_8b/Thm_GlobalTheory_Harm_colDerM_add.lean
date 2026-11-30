-- Prove2me | Theorems.hex_9a.hex_8b.Thm_GlobalTheory_Harm_colDerM_add
-- name    : GlobalTheory.Harm.colDerM_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:15:36.944804+00:00
-- url     : https://prove2.me/theorems/9a8b4fbc-ebf6-4c4c-be35-279e7b743c36
-- title:
--   Harm: col Der M add
-- statement:
--   The Harm construction uses the col Der M add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L98-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L98-L110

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
  [DecidableEq κ]

theorem GlobalTheory.Harm.colDerM_add (t : T) (X Y : Matrix κ κ R) :
    colDerM (p := p) (q := q) t (X + Y) = colDerM t X + colDerM t Y := by sorry
