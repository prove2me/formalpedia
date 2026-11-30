-- Prove2me | Theorems.hex_4f.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSemipositiveRel_constShift_f204e1894323
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSemipositiveRel_constShift_f204e1894323
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:11.245073+00:00
-- url     : https://prove2.me/theorems/4ff628b7-410b-40c0-a045-9b8b794f3e9d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Semipositive Rel const Shift f204e1894323: P2 M Ground Theory Heights  Heights Hilbert Samuel is Semipositive Rel const Shift f204e1894323
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Semipositive Rel const Shift f204e1894323 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Semipositive Rel const Shift f204e1894323 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L60-L64

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSemipositiveRel_constShift_f204e1894323 {P0 P : Ideal (MRing ι)} {A : HermLine ι}
    (hA : IsSemipositiveRel P0 P A) (η : ℝ) : IsSemipositiveRel P0 P (HermLine.constShift A η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isSemipositiveRel_constShift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSemipositiveRel_constShift_f204e1894323
