-- Prove2me | Theorems.hex_53.hex_d1.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_Ptw_main
-- name    : GlobalTheory.CompanionTheory.GL2Unfolding.Ptw.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:57:13.21616+00:00
-- url     : https://prove2.me/theorems/53d1c70c-413f-5035-93e4-85e413567bbd
-- title:
--   Ptw: main
-- statement:
--   The Ptw construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaIntegralEqGroupIntegral.lean#L13-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaIntegralEqGroupIntegral.lean#L13-L57

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
import Definitions.hex_49.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralEqGroupIntegral
import Theorems.hex_d8.hex_69.Thm_GlobalTheory_CompanionTheory_DampedZetaMajorant_Iter_main
import Theorems.hex_05.hex_6b.Thm_GlobalTheory_CompanionTheory_KTwoWhittakerSubgroup_main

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GL2Unfolding.Ptw

theorem GlobalTheory.CompanionTheory.GL2Unfolding.Ptw.main : ForS fun F _ _ _ _ _ _ ψ => ∀ (W₀ W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ), Φ ∈ LFS.SB F →
  ∀ p : Fˣ × Fˣ × GL (Fin 2) F, p.2.2 ∈ K2 F →
    iw (LFS.Wp ψ W₀ Φ) W' s p = ∫ g, Aq ψ W₀ W' Φ s (p, g) ∂LFS.hG ψ := by sorry
