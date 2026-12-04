-- Prove2me | Theorems.hex_c6.hex_d0.Thm_GlobalTheory_PMon_Gauss_isGauss_gC_of_le
-- name    : GlobalTheory.PMon.Gauss.isGauss_gC_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:31:49.532155+00:00
-- url     : https://prove2.me/theorems/c6d08d77-f567-5108-8774-cdda6505f0ea
-- title:
--   Gauss: is Gauss g C of le
-- statement:
--   The Gauss construction uses the is Gauss g C of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsGaussGCTarget.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsGaussGCTarget.lean#L11-L18

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss

theorem GlobalTheory.PMon.Gauss.isGauss_gC_of_le (l : ℕ) [Fact l.Prime] (ρ : ℝ) (h0 : (l : ℝ)⁻¹ ≤ ρ) (h1 : ρ < 1) :
    IsGauss l ρ (gC l ρ) := by sorry
