-- Prove2me | Theorems.hex_8c.hex_d3.Thm_GlobalTheory_CompanionTheory_Clozel_hasInfChar_conj_eq
-- name    : GlobalTheory.CompanionTheory.Clozel.hasInfChar_conj_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:23.486855+00:00
-- url     : https://prove2.me/theorems/8cd39856-d18d-5120-85c5-829705db3f18
-- title:
--   Clozel: has Inf Char conj eq
-- statement:
--   The Clozel construction uses the has Inf Char conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfinitesimalCharacterConjugate.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfinitesimalCharacterConjugate.lean#L21-L41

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
import Definitions.hex_09.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDetAdjointFormStatement
import Definitions.hex_37.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDetCapelliOperatorStatement
import Definitions.hex_61.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOperatorHermitianSkewStatement
import Definitions.hex_c0.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieOperatorGlRelationsStatement
import Definitions.hex_30.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultisetConjugateNegOfProdStatement
import Definitions.hex_fa.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfinitesimalCharacterConjugate
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL MeasureTheory PositivityTheory.S2.Clozel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Clozel

theorem GlobalTheory.CompanionTheory.Clozel.hasInfChar_conj_eq (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a)
    (B : π.V →ₗ[ℂ] π.V →ₗ⋆[ℂ] ℂ) (hB : IsHerm π B) (τ : E →+* ℂ) (m m' : Multiset ℂ)
    (hm : π.HasInfChar τ m) (hm' : π.HasInfChar (NumberField.ComplexEmbedding.conjugate τ) m') :
    m' = m.map fun z => -(starRingEnd ℂ) z := by sorry
