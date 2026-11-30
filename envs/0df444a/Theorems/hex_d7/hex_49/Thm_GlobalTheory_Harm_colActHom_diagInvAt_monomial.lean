-- Prove2me | Theorems.hex_d7.hex_49.Thm_GlobalTheory_Harm_colActHom_diagInvAt_monomial
-- name    : GlobalTheory.Harm.colActHom_diagInvAt_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:14:53.468485+00:00
-- url     : https://prove2.me/theorems/d74913f8-98b4-5be3-a8c1-18987a6f2a60
-- title:
--   Harm: col Act Hom diag Inv At monomial
-- statement:
--   The Harm construction uses the col Act Hom diag Inv At monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L273-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean#L273-L315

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

theorem GlobalTheory.Harm.colActHom_diagInvAt_monomial (t : T) (k : κ) (u : Rˣ) (m : Var T p q κ →₀ ℕ) (c : R) :
    colActHom (Pi.mulSingle t (diagInvAt k u)) (monomial m c : Poly R T p q κ) =
      ((u ^ colWeight m t k : Rˣ) : R) • monomial m c := by sorry
