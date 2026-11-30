-- Prove2me | Theorems.hex_a2.hex_2e.Thm_GlobalTheory_FunObj_FiniteSupport_comap_symR_congr
-- name    : GlobalTheory.FunObj.FiniteSupport.comap_symR_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T13:41:08.438586+00:00
-- url     : https://prove2.me/theorems/a22ebeb0-8e9b-4c42-b732-0c855037181a
-- title:
--   Finite Support: comap sym R congr
-- statement:
--   The Finite Support construction uses the comap sym R congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnfSupportOfNeOne.lean#L216-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnfSupportOfNeOne.lean#L216-L218

import Mathlib
import Definitions.hex_16.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FlatTensorVacuum
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CharEqOneOfOpENeZero
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiUnipotentEqProdRootExchange
import Definitions.hex_d4.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnfSupportOfNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.FiniteSupport
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.RootEx.Supp GlobalTheory.RootEx.FJUnipotent
variable {k : Type} [Field k] {a c b : ℕ}

theorem GlobalTheory.FunObj.FiniteSupport.comap_symR_congr {c' : ℕ} (hc : c = c') (h : a + c = b) (h' : a + c' = b) :
    (symR k (Fin a) c).comap (frameGL h).toMonoidHom = (symR k (Fin a) c').comap (frameGL h').toMonoidHom := by sorry
