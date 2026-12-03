-- Prove2me | Theorems.hex_60.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_prod_neg_mul_0c6acdd58ff8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_prod_neg_mul_0c6acdd58ff8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:14:49.429062+00:00
-- url     : https://prove2.me/theorems/60a70ae0-bf03-5a32-9cf9-7051f4957c71
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference prod neg mul 0c6acdd58ff8: P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference prod neg mul 0c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference prod neg mul 0c6acdd58ff8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference prod neg mul 0c6acdd58ff8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDiagonalSectionDifference.lean#L142-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDiagonalSectionDifference.lean#L142-L152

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_prod_neg_mul_0c6acdd58ff8 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (n D : ℕ) (s : Ω) :
    s * (∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * ((n : ℤ) • (1 : K → ℤ)) k))) * segre y c ^ (n + D) =
      s * segre y c ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DiagonalSectionDifference».«prod_neg_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_prod_neg_mul_0c6acdd58ff8
