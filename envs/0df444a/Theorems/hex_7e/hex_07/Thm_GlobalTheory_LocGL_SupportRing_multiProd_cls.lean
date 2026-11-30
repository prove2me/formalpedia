-- Prove2me | Theorems.hex_7e.hex_07.Thm_GlobalTheory_LocGL_SupportRing_multiProd_cls
-- name    : GlobalTheory.LocGL.SupportRing.multiProd_cls
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:14:55.044686+00:00
-- url     : https://prove2.me/theorems/7e07ffc6-bfdf-5c4f-805b-a00a3bed0d9e
-- title:
--   Support Ring: multi Prod cls
-- statement:
--   The Support Ring construction uses the multi Prod cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L273-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L273-L301

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.LocGL.SupportRing.multiProd_cls (hΨ : IsProductIso k Ψ) {h : ℕ} : ∀ {d : Fin h → ℕ} {X : Fin h → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] {N : ℕ} (hd : ∑ i, d i = N)
    (σ : ∀ i, Representation ℂ (GL (Fin (d i)) k) (X i)) (hs : ∀ i, IsSmooth (σ i))
    (hf : ∀ i, HasFiniteLength (σ i)),
    ∃ hp : HasFiniteLength (multiProd (stdBlocks d hd) σ),
      Ψ (clsGL (multiProd (stdBlocks d hd) σ) hp) = ∏ i, Ψ (clsGL (σ i) (hf i)) := by sorry
