-- Prove2me | Theorems.hex_d0.hex_39.Thm_GlobalTheory_CompanionTheory_GL2LocalData_GL2GodementVector_good_of_mem
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.GL2GodementVector.good_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:07.329783+00:00
-- url     : https://prove2.me/theorems/d039f56e-1bdd-5af5-803b-3a670317f8d2
-- title:
--   GL2 Godement Vector: good of mem
-- statement:
--   The GL2 Godement Vector construction uses the good of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementVectorDecayBound.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementVectorDecayBound.lean#L84-L89

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_4f.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementVectorDecayBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.GL2GodementVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2LocalData.GL2GodementVector.good_of_mem {ψ : AddChar F Circle} (hψ : IsStd ψ) {ν : Fˣ →* ℂˣ} (hν : IsUnit1 ν)
    {W₀ : GL (Fin 2) F → ℂ} (hW : W₀ ∈ V2 ψ ν ν⁻¹) : Good ψ W₀ := by sorry
