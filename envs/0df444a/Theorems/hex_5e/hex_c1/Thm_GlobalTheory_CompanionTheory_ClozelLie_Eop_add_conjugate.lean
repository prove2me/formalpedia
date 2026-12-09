-- Prove2me | Theorems.hex_5e.hex_c1.Thm_GlobalTheory_CompanionTheory_ClozelLie_Eop_add_conjugate
-- name    : GlobalTheory.CompanionTheory.ClozelLie.Eop_add_conjugate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:32:05.705519+00:00
-- url     : https://prove2.me/theorems/5ec1238b-80f2-5076-8b7b-b787348a2f5f
-- title:
--   Clozel Lie: Eop add conjugate
-- statement:
--   The Clozel Lie construction uses the Eop add conjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieCentralElementTrace.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieCentralElementTrace.lean#L20-L27

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_f1.hex_fc.Def_Development_AutomorphicSpectrum_PublishedTheorems_PublishedGlobalResults_HasInfCharOfIsRegAlg
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Definitions.hex_df.hex_9b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ClozelPurity_EopV
import Definitions.hex_ef.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL MeasureTheory PositivityTheory.S2.Clozel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ClozelLie
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.ClozelLie.Eop_add_conjugate (τ : E →+* ℂ) (i : Fin a) :
    Eop τ i i + Eop (ComplexEmbedding.conjugate τ) i i = lieS E a i i (atEmb τ 1) := by sorry
