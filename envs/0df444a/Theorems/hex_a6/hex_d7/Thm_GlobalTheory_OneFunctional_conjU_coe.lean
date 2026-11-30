-- Prove2me | Theorems.hex_a6.hex_d7.Thm_GlobalTheory_OneFunctional_conjU_coe
-- name    : GlobalTheory.OneFunctional.conjU_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:46.65216+00:00
-- url     : https://prove2.me/theorems/a6d7e647-f4ca-5859-b092-80ed113e6d0f
-- title:
--   One Functional: conj U coe
-- statement:
--   The One Functional construction uses the conj U coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunEquiv.lean#L166-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunEquiv.lean#L166-L166

import Mathlib
import Definitions.hex_cf.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_MinorOrderedEntries
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneFunctional

theorem GlobalTheory.OneFunctional.conjU_coe (n : ℕ) (g : U n) : (conjU n g).1 = (star g.1)ᵀ := by sorry

attribute [defeq] GlobalTheory.OneFunctional.conjU_coe
