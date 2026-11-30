-- Prove2me | Theorems.hex_ac.hex_22.Thm_GlobalTheory_OneFunctional_Iso_finrank_invFun
-- name    : GlobalTheory.OneFunctional.Iso.finrank_invFun
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:25:34.908384+00:00
-- url     : https://prove2.me/theorems/ac22d59c-1cca-481e-b9b2-b58a9d8cc6c5
-- title:
--   Iso: finrank inv Fun
-- statement:
--   The Iso construction uses the finrank inv Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunEquiv.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunEquiv.lean#L87-L90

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
variable {G H K V W X : Type} [Monoid G] [Monoid H] [Monoid K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.OneFunctional.Iso.finrank_invFun {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (h : Iso ρ σ) :
    Module.finrank ℂ (invFun ρ) = Module.finrank ℂ (invFun σ) := by sorry
