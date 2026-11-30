-- Prove2me | Theorems.hex_74.hex_18.Thm_GlobalTheory_LocGL_SupportRing_pos_cls
-- name    : GlobalTheory.LocGL.SupportRing.pos_cls
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:14:42.192754+00:00
-- url     : https://prove2.me/theorems/741837d6-2b48-53c1-8c69-9ca9e6ae0e81
-- title:
--   Support Ring: pos cls
-- statement:
--   The Support Ring construction uses the pos cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L183-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L183-L186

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
variable {A : Type 1} [CommRing A]
variable {Ψ : GrothGL k ≃+ A}

theorem GlobalTheory.LocGL.SupportRing.pos_cls {n : ℕ} (π : Representation ℂ (GL (Fin n) k) V) (h : HasFiniteLength π) :
    Pos Ψ (Ψ (clsGL π h)) := by sorry
