-- Prove2me | Theorems.hex_6a.hex_e5.Thm_GlobalTheory_CompanionTheory_GL2LocalData_HaarTinv_integrable_tinv_iff
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv.integrable_tinv_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:40.734132+00:00
-- url     : https://prove2.me/theorems/6ae5187b-f52f-5c00-b57c-ae533274ffa2
-- title:
--   Haar Tinv: integrable tinv iff
-- statement:
--   The Haar Tinv construction uses the integrable tinv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableTinvIff.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableTinvIff.lean#L88-L94

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTinvIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2LocalData.HaarTinv.integrable_tinv_iff {E : Type*} [NormedAddCommGroup E] (ψ : AddChar F Circle)
    (f : GL (Fin 2) F → E) :
    Integrable (fun g => f (tinv g)) (LFS.hG ψ) ↔ Integrable f (LFS.hG ψ) := by sorry
