-- Prove2me | Theorems.hex_89.hex_fb.Thm_GlobalTheory_CompanionTheory_WhittakerTrans_rt_mem
-- name    : GlobalTheory.CompanionTheory.WhittakerTrans.rt_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:52.26439+00:00
-- url     : https://prove2.me/theorems/89fb925f-ed1d-5cbe-ab8c-e82412e999f1
-- title:
--   Whittaker Trans: rt mem
-- statement:
--   The Whittaker Trans construction uses the rt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRightTranslation.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRightTranslation.lean#L33-L36

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTrans
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.WhittakerTrans.rt_mem {φ : (Fin 2 → F) → ℂ} (hφ : φ ∈ GodementSectionLocal.schwartzBruhat2 F)
    (k : GL (Fin 2) F) : rt φ k ∈ GodementSectionLocal.schwartzBruhat2 F := by sorry
