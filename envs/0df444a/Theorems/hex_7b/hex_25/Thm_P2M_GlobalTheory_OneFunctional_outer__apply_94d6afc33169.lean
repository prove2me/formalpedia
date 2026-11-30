-- Prove2me | Theorems.hex_7b.hex_25.Thm_P2M_GlobalTheory_OneFunctional_outer__apply_94d6afc33169
-- name    : P2M_GlobalTheory_OneFunctional_outer__apply_94d6afc33169
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:09:34.784869+00:00
-- url     : https://prove2.me/theorems/7b25cc33-dfa9-5ec7-8a51-cbf1b8e49681
-- title:
--   P2 M Global Theory One Functional outer  apply 94d6afc33169: P2 M Global Theory One Functional outer  apply 94d6afc33169
-- statement:
--   The P2 M Global Theory One Functional outer  apply 94d6afc33169 construction uses the P2 M Global Theory One Functional outer  apply 94d6afc33169 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunEquiv.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NonemptyInvFunEquiv.lean#L142-L143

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
variable {ι G H : Type} [Monoid G] [Monoid H] {V W : ι → Type} [∀ τ, AddCommGroup (V τ)] [∀ τ, Module ℂ (V τ)]
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]

theorem P2M_GlobalTheory_OneFunctional_outer__apply_94d6afc33169 (ρ : ∀ τ, Representation ℂ (H × G) (V τ)) (h : ι → H) (g : ι → G) :
    outer₂ ρ (h, g) = PiTensorProduct.map fun τ => ρ τ (h τ, g τ) := by sorry

alias «GlobalTheory».«OneFunctional».«outer₂_apply» := P2M_GlobalTheory_OneFunctional_outer__apply_94d6afc33169
