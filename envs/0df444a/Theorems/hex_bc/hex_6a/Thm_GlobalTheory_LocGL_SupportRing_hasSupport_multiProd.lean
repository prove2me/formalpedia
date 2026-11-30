-- Prove2me | Theorems.hex_bc.hex_6a.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_multiProd
-- name    : GlobalTheory.LocGL.SupportRing.hasSupport_multiProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:46:16.243008+00:00
-- url     : https://prove2.me/theorems/bc6acdd2-cc14-5019-a092-dd4dea5a9f48
-- title:
--   Support Ring: has Support multi Prod
-- statement:
--   The Support Ring construction uses the has Support multi Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L449-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSupportOfIsSubquotientProdIrr.lean#L449-L459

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.LocGL.SupportRing.hasSupport_multiProd (hZ : GlobalTheory.Published.ZelevinskyPolynomialRing) {c N : ℕ} {d : Fin c → ℕ}
    (hd : ∑ a, d a = N) {X : Fin c → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)) (hs : ∀ a, IsSmooth (σ a))
    (hi : ∀ a, (σ a).IsIrreducible) {t : Fin c → Multiset (IrrGL k)} (ht : ∀ a, HasSupport (σ a) (t a))
    (hI : (multiProd (stdBlocks d hd) σ).IsIrreducible) :
    HasSupport (multiProd (stdBlocks d hd) σ) (∑ a, t a) := by sorry
