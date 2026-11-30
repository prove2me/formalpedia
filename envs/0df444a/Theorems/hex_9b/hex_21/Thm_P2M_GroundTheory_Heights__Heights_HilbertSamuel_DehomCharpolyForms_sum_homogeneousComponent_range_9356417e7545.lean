-- Prove2me | Theorems.hex_9b.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_sum_homogeneousComponent_range_9356417e7545
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_sum_homogeneousComponent_range_9356417e7545
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:02.349553+00:00
-- url     : https://prove2.me/theorems/9b2144f3-9d99-5a74-8312-485fc4e9b512
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms sum homogeneous Component range 9356417e7545: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms sum homoge
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms sum homogeneous Component range 9356417e7545 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms sum homogeneous Component range 9356417e7545 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L17-L24

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_sum_homogeneousComponent_range_9356417e7545 {σ : Type*} (G : MvPolynomial σ ℚ) {N : ℕ} (hN : G.totalDegree ≤ N) :
    ∑ e ∈ Finset.range (N + 1), homogeneousComponent e G = G := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«sum_homogeneousComponent_range» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_sum_homogeneousComponent_range_9356417e7545
