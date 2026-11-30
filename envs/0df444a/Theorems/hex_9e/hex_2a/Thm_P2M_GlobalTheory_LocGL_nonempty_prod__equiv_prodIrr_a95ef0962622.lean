-- Prove2me | Theorems.hex_9e.hex_2a.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_a95ef0962622
-- name    : P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_a95ef0962622
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:02:58.832841+00:00
-- url     : https://prove2.me/theorems/9e2a2075-f306-515b-98d6-cd6ad3e4b838
-- title:
--   P2 M Global Theory Loc GL nonempty prod  equiv prod Irr a95ef0962622: P2 M Global Theory Loc GL nonempty prod  equiv prod Irr a95ef0962622
-- statement:
--   The P2 M Global Theory Loc GL nonempty prod  equiv prod Irr a95ef0962622 construction uses the P2 M Global Theory Loc GL nonempty prod  equiv prod Irr a95ef0962622 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivProdIrrTw.lean#L397-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsEquivProdIrrTw.lean#L397-L402

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}

theorem P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_a95ef0962622 {r t : ℕ} (π₁ : Representation ℂ (GL (Fin r) k) V) (s₁ : IsSmooth π₁)
    (i₁ : π₁.IsIrreducible) (π₂ : Representation ℂ (GL (Fin t) k) W) (s₂ : IsSmooth π₂) (i₂ : π₂.IsIrreducible)
    (hd : ∑ a, (![IrrGL.of π₁ s₁ i₁, IrrGL.of π₂ s₂ i₂] a).1 = r + t) :
    Nonempty ((prod₂ π₁ π₂).Equiv (prodIrr ![IrrGL.of π₁ s₁ i₁, IrrGL.of π₂ s₂ i₂] hd)) := by sorry

alias «GlobalTheory».«LocGL».«nonempty_prod₂_equiv_prodIrr» := P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_a95ef0962622
