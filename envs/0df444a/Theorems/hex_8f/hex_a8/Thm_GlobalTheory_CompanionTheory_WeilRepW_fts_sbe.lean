-- Prove2me | Theorems.hex_8f.hex_a8.Thm_GlobalTheory_CompanionTheory_WeilRepW_fts_sbe
-- name    : GlobalTheory.CompanionTheory.WeilRepW.fts_sbe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:38.529847+00:00
-- url     : https://prove2.me/theorems/8fa89f95-a5f6-55c2-a7cb-e6aa142804ed
-- title:
--   Weil Rep W: fts sbe
-- statement:
--   The Weil Rep W construction uses the fts sbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationWhittakerHypothesis.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationWhittakerHypothesis.lean#L45-L53

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesisStatement
import Definitions.hex_bc.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesisStatement
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesis
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_5a.hex_1d.Thm_GlobalTheory_CompanionTheory_SplitRep_chi_add
import Theorems.hex_36.hex_b5.Thm_GlobalTheory_CompanionTheory_SplitRep_fts_sbe
import Theorems.hex_6e.hex_c5.Thm_GlobalTheory_CompanionTheory_SplitRep_modulus_neg_one
import Theorems.hex_b8.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_continuous_norm_of
import Theorems.hex_52.hex_98.Thm_GlobalTheory_CompanionTheory_WeilSB_isLocallyConstant_char
import Theorems.hex_c6.hex_71.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_comp
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_mul
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_25.hex_dc.Thm_P2M_GlobalTheory_CompanionTheory_SplitRep_modulus_neg__6735287b6630

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilRepW
open GlobalTheory.CompanionTheory.WeilSB (sb_comp sb_mul isLocallyConstant_char continuous_norm_of)
open GlobalTheory.CompanionTheory.SplitRep (chi_add modulus_neg_one modulus_neg')
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.WeilRepW.fts_sbe {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) (μ : Measure E)
    [μ.IsAddHaarMeasure] {Φ : E → ℂ} (hΦ : Φ ∈ SBE E) : FTs χ (conj F E) μ Φ ∈ SBE E := by sorry
