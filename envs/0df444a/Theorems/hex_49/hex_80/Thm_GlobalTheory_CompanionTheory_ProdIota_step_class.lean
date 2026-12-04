-- Prove2me | Theorems.hex_49.hex_80.Thm_GlobalTheory_CompanionTheory_ProdIota_step_class
-- name    : GlobalTheory.CompanionTheory.ProdIota.step_class
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:51:21.353344+00:00
-- url     : https://prove2.me/theorems/4980b482-919b-55a2-bcb8-1b596407b12f
-- title:
--   Prod Iota: step class
-- statement:
--   The Prod Iota construction uses the step class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductReverseContragredientHolds.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductReverseContragredientHolds.lean#L84-L89

import Mathlib
import Definitions.hex_71.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_UnlinkedIrreducibility_ProdIotaRev
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquiv
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductReverseContragredientHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdIota
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.ProdIota.step_class {N h : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin N) k) V}
    (d : Fin h → ℕ) (hd : ∑ a, d a = N) {Y : Fin h → Type} [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)]
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (Y a)) (hs : ∀ a, IsSmooth (σ a)) (hi : ∀ a, (σ a).IsIrreducible)
    (A : Nonempty (ρ.Equiv (multiProd (stdBlocks d hd) σ))) :
    Nonempty (ρ.Equiv (prodIrr (fun a => IrrGL.of (σ a) (hs a) (hi a)) hd)) := by sorry
