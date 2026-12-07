-- Prove2me | Theorems.hex_56.hex_f5.Thm_GlobalTheory_CompanionTheory_PFTBound_ftN_mem
-- name    : GlobalTheory.CompanionTheory.PFTBound.ftN_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:55:14.860905+00:00
-- url     : https://prove2.me/theorems/56f5b99f-6f5a-5b04-8dfd-06ea11a55b61
-- title:
--   PFTBound: ft N mem
-- statement:
--   The PFTBound construction uses the ft N mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierContinuousBoundedSupport.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierContinuousBoundedSupport.lean#L47-L57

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

theorem GlobalTheory.CompanionTheory.PFTBound.ftN_mem (ψ : AddChar F Circle) (hψ : IsStd ψ) {φ : (Fin 2 → F) → ℂ}
    (hφ : φ ∈ GodementSectionLocal.schwartzBruhat2 F) :
    ftN ψ φ ∈ GodementSectionLocal.schwartzBruhat2 F := by sorry
