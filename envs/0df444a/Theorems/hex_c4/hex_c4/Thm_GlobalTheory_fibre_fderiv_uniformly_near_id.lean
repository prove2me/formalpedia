-- Prove2me | Theorems.hex_c4.hex_c4.Thm_GlobalTheory_fibre_fderiv_uniformly_near_id
-- name    : GlobalTheory.fibre_fderiv_uniformly_near_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:26.526525+00:00
-- url     : https://prove2.me/theorems/c4c42d68-74d5-57d5-bd3d-f155999e5921
-- title:
--   Global Theory: fibre fderiv uniformly near id
-- statement:
--   The Global Theory construction uses the fibre fderiv uniformly near id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformDerivativeApprox.lean#L6-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformDerivativeApprox.lean#L6-L52

import Mathlib
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformDerivativeApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Metric
open GlobalTheory

theorem GlobalTheory.fibre_fderiv_uniformly_near_id :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E × E → E) (U : Set (E × E)), IsOpen U → ContDiffOn ℝ 1 F U → ∀ (K : Set E), IsCompact K → (∀ z ∈ K, (z, (0 : E)) ∈ U) → (∀ z ∈ K, ∀ η : E, HasDerivAt (fun s : ℝ => F (z, s • η)) η 0) → ∀ (ε : ℝ), 0 < ε → ∃ δ > 0, ∃ L : E → E → E →L[ℝ] E, ∀ z ∈ K, ∀ η : E, ‖η‖ ≤ δ → (z, η) ∈ U ∧ HasFDerivAt (fun η' => F (z, η')) (L z η) η ∧ ‖L z η - ContinuousLinearMap.id ℝ E‖ ≤ ε := by sorry
