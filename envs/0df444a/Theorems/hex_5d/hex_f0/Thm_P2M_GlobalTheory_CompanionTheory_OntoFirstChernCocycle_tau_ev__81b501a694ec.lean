-- Prove2me | Theorems.hex_5d.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tau_ev__81b501a694ec
-- name    : P2M_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tau_ev__81b501a694ec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:24.108735+00:00
-- url     : https://prove2.me/theorems/5df049ed-4db8-5d8d-a539-6f03f04f3c51
-- title:
--   P2 M Global Theory Companion Theory Onto First Chern Cocycle tau ev  81b501a694ec: P2 M Global Theory Companion Theory Onto First Chern Cocycle tau ev  81b501a694ec
-- statement:
--   The P2 M Global Theory Companion Theory Onto First Chern Cocycle tau ev  81b501a694ec construction uses the P2 M Global Theory Companion Theory Onto First Chern Cocycle tau ev  81b501a694ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L221-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L221-L236

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}

theorem P2M_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tau_ev__81b501a694ec (D : E.LineData Y) {T : Thick (smFun Y q)} {V V₁ V₂ : Y.Opens} (h : InU V T) (p : Pt T ⟶ D.Y)
    (σ₁ : (V₁ : Scheme.{0}) ⟶ D.Y) (σ₂ : (V₂ : Scheme.{0}) ⟶ D.Y) (k₁ : V ≤ V₁) (k₂ : V ≤ V₂) (h₁ : InU V₁ T) (h₂ : InU V₂ T)
    (haa : (Y.homOfLE k₁ ≫ σ₁) ≫ D.f = (Y.homOfLE k₂ ≫ σ₂) ≫ D.f) (hp₁ : p ≫ D.f = (lf T h₁ ≫ σ₁) ≫ D.f)
    (hp₂ : p ≫ D.f = (lf T h₂ ≫ σ₂) ≫ D.f) (t t' : T.Bˣ)
    (ht : Ideal.Quotient.mk T.J (t : T.B) = gam T (Units.val (D.u p (lf T h₁ ≫ σ₁) hp₁)))
    (ht' : Ideal.Quotient.mk T.J (t' : T.B) = gam T (Units.val (D.u p (lf T h₂ ≫ σ₂) hp₂)))
    (u : Γ(Y, V)) (hu : V.topIso.inv.hom u = Units.val (D.u _ _ haa)) :
    Ideal.Quotient.mk T.J (t : T.B) * ev T h u = Ideal.Quotient.mk T.J (t' : T.B) := by sorry

alias «GlobalTheory».«CompanionTheory».«OntoFirstChernCocycle».«tau_ev'» := P2M_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tau_ev__81b501a694ec
