-- Prove2me | Theorems.hex_c3.hex_89.Thm_GlobalTheory_CompanionTheory_GJTwo_PhkS_exists_nhds_invariant
-- name    : GlobalTheory.CompanionTheory.GJTwo.PhkS.exists_nhds_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:31.215493+00:00
-- url     : https://prove2.me/theorems/c38943c1-96e9-57dc-a26f-50faa0afcf97
-- title:
--   Phk S: exists nhds invariant
-- statement:
--   The Phk S construction uses the exists nhds invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean#L11-L48

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS

theorem GlobalTheory.CompanionTheory.GJTwo.PhkS.exists_nhds_invariant {G : Type*} [TopologicalSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G] {Φ : G → ℂ} (hlc : IsLocallyConstant Φ) (hc : HasCompactSupport Φ) :
    ∃ V ∈ nhds (0 : G), ∀ x, ∀ z ∈ V, Φ (x + z) = Φ x := by sorry
