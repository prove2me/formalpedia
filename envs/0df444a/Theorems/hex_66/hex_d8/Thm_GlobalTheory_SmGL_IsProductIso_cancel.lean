-- Prove2me | Theorems.hex_66.hex_d8.Thm_GlobalTheory_SmGL_IsProductIso_cancel
-- name    : GlobalTheory.SmGL.IsProductIso.cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:13:08.474054+00:00
-- url     : https://prove2.me/theorems/66d80688-eb7d-513f-8731-8317044daf25
-- title:
--   Is Product Iso: cancel
-- statement:
--   The Is Product Iso construction uses the cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean#L302-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsCellOfIsSubquotient.lean#L302-L313

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory
open GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
variable {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}

theorem GlobalTheory.SmGL.IsProductIso.cancel [IsDomain A] (hΨ : IsProductIso k Ψ) {r t : ℕ}
    (π₁ π₂ : IrrRep (GL (Fin r) k)) (τ : IrrRep (GL (Fin t) k))
    (φ : (prod₂ π₁.ρ τ.ρ).Equiv (prod₂ π₂.ρ τ.ρ)) : Nonempty (π₁.ρ.Equiv π₂.ρ) := by sorry
