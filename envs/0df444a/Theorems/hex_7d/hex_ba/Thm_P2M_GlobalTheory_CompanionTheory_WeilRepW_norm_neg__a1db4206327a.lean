-- Prove2me | Theorems.hex_7d.hex_ba.Thm_P2M_GlobalTheory_CompanionTheory_WeilRepW_norm_neg__a1db4206327a
-- name    : P2M_GlobalTheory_CompanionTheory_WeilRepW_norm_neg__a1db4206327a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:32:23.20536+00:00
-- url     : https://prove2.me/theorems/7dba566a-b17f-5923-8d2e-a9206ed28edf
-- title:
--   P2 M Global Theory Companion Theory Weil Rep W norm neg  a1db4206327a: P2 M Global Theory Companion Theory Weil Rep W norm neg  a1db4206327a
-- statement:
--   The P2 M Global Theory Companion Theory Weil Rep W norm neg  a1db4206327a construction uses the P2 M Global Theory Companion Theory Weil Rep W norm neg  a1db4206327a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationWhittakerHypothesis.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilRepresentationWhittakerHypothesis.lean#L27-L29

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesisStatement
import Definitions.hex_bc.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantHypothesisStatement
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationWhittakerHypothesis
import Theorems.hex_5a.hex_1d.Thm_GlobalTheory_CompanionTheory_SplitRep_chi_add
import Theorems.hex_6e.hex_c5.Thm_GlobalTheory_CompanionTheory_SplitRep_modulus_neg_one
import Theorems.hex_b8.hex_84.Thm_GlobalTheory_CompanionTheory_WeilSB_continuous_norm_of
import Theorems.hex_52.hex_98.Thm_GlobalTheory_CompanionTheory_WeilSB_isLocallyConstant_char
import Theorems.hex_c6.hex_71.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_comp
import Theorems.hex_1a.hex_4c.Thm_GlobalTheory_CompanionTheory_WeilSB_sb_mul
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

theorem P2M_GlobalTheory_CompanionTheory_WeilRepW_norm_neg__a1db4206327a (x : E) : Algebra.norm F (-x) = Algebra.norm F x := by sorry

alias «GlobalTheory».«CompanionTheory».«WeilRepW».«norm_neg'» := P2M_GlobalTheory_CompanionTheory_WeilRepW_norm_neg__a1db4206327a
