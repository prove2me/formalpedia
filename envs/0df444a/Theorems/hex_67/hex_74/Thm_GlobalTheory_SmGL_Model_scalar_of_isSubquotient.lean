-- Prove2me | Theorems.hex_67.hex_74.Thm_GlobalTheory_SmGL_Model_scalar_of_isSubquotient
-- name    : GlobalTheory.SmGL.Model.scalar_of_isSubquotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:34:17.026118+00:00
-- url     : https://prove2.me/theorems/6774d268-0720-5fbf-ac1b-706b473cdb2e
-- title:
--   Model: scalar of is Subquotient
-- statement:
--   The Model construction uses the scalar of is Subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NotInSupportOfSubsingleton.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/NotInSupportOfSubsingleton.lean#L86-L92

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Model
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.SmGL.Model.scalar_of_isSubquotient {G : Type} [Group G] {σ : Representation ℂ G W} {ρ : Representation ℂ G V}
    (h : IsSubquotient σ ρ) {g : G} {c : ℂ} (hc : ∀ v, ρ g v = c • v) (w : W) : σ g w = c • w := by sorry
