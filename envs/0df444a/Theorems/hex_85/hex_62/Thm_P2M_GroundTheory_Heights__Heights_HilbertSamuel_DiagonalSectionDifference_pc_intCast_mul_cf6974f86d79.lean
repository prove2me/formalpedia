-- Prove2me | Theorems.hex_85.hex_62.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_intCast_mul_cf6974f86d79
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_intCast_mul_cf6974f86d79
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:14:49.285953+00:00
-- url     : https://prove2.me/theorems/856266ba-6c8c-559e-9ac0-a633c180e692
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference pc int Cast mul cf6974f86d79: P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference pc int Cast
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference pc int Cast mul cf6974f86d79 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference pc int Cast mul cf6974f86d79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDiagonalSectionDifference.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDiagonalSectionDifference.lean#L49-L50

import Mathlib
import Definitions.hex_3f.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_5b.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGraded
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_e3.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedSpanProducts
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
variable {Ω : Type} [Field Ω] {q : ℕ} (w : Fin q → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_intCast_mul_cf6974f86d79 (N : ℤ) {a : ℕ} {x : Ω} (hx : x ∈ pc w a) : (N : Ω) * x ∈ pc w a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DiagonalSectionDifference».«pc_intCast_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_intCast_mul_cf6974f86d79
