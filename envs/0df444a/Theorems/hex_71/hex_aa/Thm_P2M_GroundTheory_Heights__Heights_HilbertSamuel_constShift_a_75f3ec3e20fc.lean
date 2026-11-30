-- Prove2me | Theorems.hex_71.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_a_75f3ec3e20fc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_a_75f3ec3e20fc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:43.420654+00:00
-- url     : https://prove2.me/theorems/71aa8369-380e-510a-b718-99ba11a10d7d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift a 75f3ec3e20fc: P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift a 75f3ec3e20fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift a 75f3ec3e20fc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift a 75f3ec3e20fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L18-L19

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_a_75f3ec3e20fc (A : HermLine ι) (η : ℝ) : (HermLine.constShift A η).a = A.a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«constShift_a» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_a_75f3ec3e20fc
