-- Prove2me | Theorems.hex_83.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockDegList_eq_af4f58ab6632
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockDegList_eq_af4f58ab6632
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:47.058343+00:00
-- url     : https://prove2.me/theorems/83c879e1-650f-4524-bfbc-01a1ff6e416a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel two Block Deg List eq af4f58ab6632: P2 M Ground Theory Heights  Heights Hilbert Samuel two Block Deg List eq af4f58ab6632
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel two Block Deg List eq af4f58ab6632 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel two Block Deg List eq af4f58ab6632 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockCycle.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockCycle.lean#L46-L50

import Mathlib
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
import Definitions.hex_38.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockCycle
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockDegList_eq_af4f58ab6632 (m m' : ConeMetric ℂ (Ix κ)) (D i : ℕ) (j : Fin D) :
    twoBlockDegList D i j = (twoBlockList m m' D i (if (j : ℕ) < i then j.castSucc else j.succ)).a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«twoBlockDegList_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_twoBlockDegList_eq_af4f58ab6632
