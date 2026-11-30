-- Prove2me | Theorems.hex_62.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_integral_polydisc_gauss_668a4871b227
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_integral_polydisc_gauss_668a4871b227
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:15.40174+00:00
-- url     : https://prove2.me/theorems/62dd327c-8bff-5a5a-b178-7f5668234afe
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel integral polydisc gauss 668a4871b227: P2 M Ground Theory Heights  Heights Hilbert Samuel integral polydisc gauss 668a4871b227
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel integral polydisc gauss 668a4871b227 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel integral polydisc gauss 668a4871b227 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPolydiscSubmean.lean#L12-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPolydiscSubmean.lean#L12-L49

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_90.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PolydiscMean
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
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
open MeasureTheory Set Metric Real
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_integral_polydisc_gauss_668a4871b227 (D n : ℕ) (lam : Fin D → ℝ) (R : ℝ) (hn : 0 < n) (hR : 0 < R) :
    ∫ z in closedBall (0 : Fin D → ℂ) (R / Real.sqrt n),
        Real.exp (-(n : ℝ) * ∑ j, lam j * ‖z j‖ ^ 2) =
      ((n : ℝ) ^ D)⁻¹ * ∏ j, gaussDiscMass (lam j) R := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«integral_polydisc_gauss» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_integral_polydisc_gauss_668a4871b227
