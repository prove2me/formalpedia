-- Prove2me | Theorems.hex_61.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_log_d37ee2444220
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_log_d37ee2444220
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:49:16.255334+00:00
-- url     : https://prove2.me/theorems/6199e3e2-ca1a-479a-84b6-84448914ccd7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form log d37ee2444220: P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form log d37ee2444220
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form log d37ee2444220 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form log d37ee2444220 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviLogFlat.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviLogFlat.lean#L51-L58

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviLogFlat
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_log_d37ee2444220 {F : (J → ℂ) → ℝ} {z : J → ℂ} (hF : ContDiffAt ℝ 2 F z) (hpos : 0 < F z) (w : J → ℂ) :
    leviForm (fun x => Real.log (F x)) z w =
      leviForm F z w / F z - ((fderiv ℝ F z w) ^ 2 + (fderiv ℝ F z (Complex.I • w)) ^ 2) / (4 * F z ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«leviForm_log» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_log_d37ee2444220
