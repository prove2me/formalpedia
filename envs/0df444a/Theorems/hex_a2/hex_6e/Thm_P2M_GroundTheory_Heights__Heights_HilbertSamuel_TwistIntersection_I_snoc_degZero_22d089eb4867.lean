-- Prove2me | Theorems.hex_a2.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_I_snoc_degZero_22d089eb4867
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_I_snoc_degZero_22d089eb4867
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:50:20.950417+00:00
-- url     : https://prove2.me/theorems/a26eebb0-bb6f-5aa7-bbc6-27ff0d282a30
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection I snoc deg Zero 22d089eb4867: P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection I snoc deg Zero 22d089eb4867
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection I snoc deg Zero 22d089eb4867 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection I snoc deg Zero 22d089eb4867 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistIntersection.lean#L51-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistIntersection.lean#L51-L72

import Mathlib
import Definitions.hex_63.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersection
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_43.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwistIntersection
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwistIntersection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_I_snoc_degZero_22d089eb4867 {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ} (hI : IsIntersectionFamily I)
    {P : Ideal (MRing ι)} {n : ℕ} {L : Fin n → HermLine ι} {B : HermLine ι} (hP : IsArithVar P (n + 1))
    (hL : ∀ j, IsSmoothHerm (L j)) (hB : IsSmoothHerm B) (ha : B.a = 0) :
    I P (n + 1) (Fin.snoc L B) = -ptsIntegral P (pot L) (logNorm B 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwistIntersection».«I_snoc_degZero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_I_snoc_degZero_22d089eb4867
