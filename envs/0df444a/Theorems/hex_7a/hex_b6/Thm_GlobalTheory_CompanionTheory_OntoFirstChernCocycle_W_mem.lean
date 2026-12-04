-- Prove2me | Theorems.hex_7a.hex_b6.Thm_GlobalTheory_CompanionTheory_OntoFirstChernCocycle_W_mem
-- name    : GlobalTheory.CompanionTheory.OntoFirstChernCocycle.W_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:20:39.699042+00:00
-- url     : https://prove2.me/theorems/7ab60ff5-506b-51b9-9004-8bb8d196cd07
-- title:
--   Onto First Chern Cocycle: W mem
-- statement:
--   The Onto First Chern Cocycle construction uses the W mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L125-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean#L125-L131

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
variable {Cc : Type 1} [Category.{0} Cc] (g : Cc ⥤ Thick (smFun Y q))
variable {g} {D : E.LineData Y}

theorem GlobalTheory.CompanionTheory.OntoFirstChernCocycle.W_mem (Λ : CLiftK g D) (e : ∀ c, Pt (g.obj c) ⟶ D.Y) (he : ∀ c, Λ.p c ≫ D.f = e c ≫ D.f)
    (hn : ∀ {c c' : Cc} (φ : c ⟶ c'), qm (g.map φ) ≫ e c = e c') (t : ∀ c, ((HH g).obj c)ˣ)
    (ht : ∀ c, Ideal.Quotient.mk (g.obj c).J (show (g.obj c).B from (t c : (HH g).obj c)) =
      gam (g.obj c) (D.u _ _ (he c) : Γ(Pt (g.obj c), ⊤))) {c c' : Cc} (φ : c ⟶ c') :
    ((tw (fun φ => wΛ Λ φ) t φ : ((HH g).obj c')ˣ) : (HH g).obj c') - 1 ∈ (a1 g).S c' := by sorry
