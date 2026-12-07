-- Prove2me | Theorems.hex_c2.hex_43.Thm_GlobalTheory_CompanionTheory_PFTBound_exists_entry_bound
-- name    : GlobalTheory.CompanionTheory.PFTBound.exists_entry_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:34.567623+00:00
-- url     : https://prove2.me/theorems/c243c69d-47a7-51d8-a5f5-6635667738e0
-- title:
--   PFTBound: exists entry bound
-- statement:
--   The PFTBound construction uses the exists entry bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierContinuousBoundedSupport.lean#L19-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierContinuousBoundedSupport.lean#L19-L35

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_19.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationThirdHypothesis
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
import Definitions.hex_af.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierContinuousBoundedSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PFTBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.PFTBound.exists_entry_bound {s : Set (Matrix (Fin 2) (Fin 2) F)} (hs : IsCompact s) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ A ∈ s, ∀ i j, (modulus (A i j) : ℝ) ≤ R := by sorry
