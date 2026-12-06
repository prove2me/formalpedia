-- Prove2me | Theorems.hex_aa.hex_b0.Thm_GlobalTheory_CompanionTheory_FibGr_serre_red
-- name    : GlobalTheory.CompanionTheory.FibGr.serre_red
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:04:06.06414+00:00
-- url     : https://prove2.me/theorems/aab09b54-d8e1-53f4-9877-6b2fe869c855
-- title:
--   Fib Gr: serre red
-- statement:
--   The Fib Gr construction uses the serre red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittLevelOneGradedFinite.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittLevelOneGradedFinite.lean#L60-L65

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Definitions.hex_44.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfLift
import Definitions.hex_23.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCechCohomologyFinite
import Definitions.hex_51.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverCupActionBasis
import Definitions.hex_15.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableCoverCechVanishing
import Definitions.hex_34.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedWittIsNoetherian
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_90.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobSerre
import Definitions.hex_55.hex_d8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_PolyAll
import Definitions.hex_cc.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PreimageMono
import Definitions.hex_37.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittLevelOneGradedFinite
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FibGr
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} (hI : I = ⊥) {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {γ : DividedPowers I} {p : ℕ}

theorem GlobalTheory.CompanionTheory.FibGr.serre_red [IsNoetherianRing R] (F : Thick (nlFun γ p X q κ) ⥤ ModuleCat.{0} R) (Q : ObjectProperty (Thick (nlFun γ p X q κ)))
    {ι : Type} (U : ι → X.Opens) (j : ℕ)
    (h : ∀ a b, a + b = j → Module.Finite R ((CrystallineSemistableComparison.Pb.cechH F (fun α => St Q {U α}) b).cx.H a)) :
    Module.Finite R (HU F (St Q (Set.range U)) j) := by sorry
