-- Prove2me | Theorems.hex_8c.hex_3d.Thm_GlobalTheory_LocGL_SupportRing_pos_pc_sub
-- name    : GlobalTheory.LocGL.SupportRing.pos_pc_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:11:47.4634+00:00
-- url     : https://prove2.me/theorems/8c3d4ddc-455e-53a4-b75a-88936f230732
-- title:
--   Support Ring: pos pc sub
-- statement:
--   The Support Ring construction uses the pos pc sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L309-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L309-L331

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.SupportRing
open GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}

theorem GlobalTheory.LocGL.SupportRing.pos_pc_sub (hΨ : IsProductIso k Ψ) {N : ℕ} {π : Representation ℂ (GL (Fin N) k) V}
    {s : Multiset (IrrGL k)} (h : HasSupport π s) (hs : IsSmooth π) (hi : π.IsIrreducible) :
    Pos Ψ (pc Ψ s - bas Ψ (IrrGL.of π hs hi)) := by sorry
