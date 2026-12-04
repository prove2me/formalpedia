-- Prove2me | Theorems.hex_56.hex_a2.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_tau_ev
-- name    : GlobalTheory.CompanionTheory.OntoFirstChernCocycle.tau_ev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:21:06.03426+00:00
-- url     : https://prove2.me/theorems/56a2aff4-52f4-5a7b-bbb3-d102331e51a6
-- title:
--   Onto First Chern Cocycle: tau ev
-- statement:
--   The Onto First Chern Cocycle construction uses the tau ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L89-L100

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

theorem GlobalTheory.CompanionTheory.OntoFirstChernCocycle.tau_ev (D : E.LineData Y) {T : Thick (smFun Y q)} {V : Y.Opens} (h : InU V T) (p : Pt T ⟶ D.Y)
    (a a' : (V : Scheme.{0}) ⟶ D.Y) (haa : a ≫ D.f = a' ≫ D.f) (hp : p ≫ D.f = (lf T h ≫ a) ≫ D.f)
    (hp' : p ≫ D.f = (lf T h ≫ a') ≫ D.f) (t t' : T.Bˣ)
    (ht : Ideal.Quotient.mk T.J (t : T.B) = gam T (D.u p (lf T h ≫ a) hp : Γ(Pt T, ⊤)))
    (ht' : Ideal.Quotient.mk T.J (t' : T.B) = gam T (D.u p (lf T h ≫ a') hp' : Γ(Pt T, ⊤)))
    (u : Γ(Y, V)) (hu : V.topIso.inv.hom u = (D.u a a' haa : Γ((V : Scheme.{0}), ⊤))) :
    Ideal.Quotient.mk T.J (t : T.B) * ev T h u = Ideal.Quotient.mk T.J (t' : T.B) := by sorry
