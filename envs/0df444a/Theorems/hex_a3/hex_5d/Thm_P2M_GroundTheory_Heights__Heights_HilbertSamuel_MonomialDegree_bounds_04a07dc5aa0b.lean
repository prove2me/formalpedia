-- Prove2me | Theorems.hex_a3.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bounds_04a07dc5aa0b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bounds_04a07dc5aa0b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:25:30.810225+00:00
-- url     : https://prove2.me/theorems/a35d24e1-7bdc-41cf-9454-761da21fd543
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree bounds 04a07dc5aa0b: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree bounds 04a07dc5aa0b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree bounds 04a07dc5aa0b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree bounds 04a07dc5aa0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L282-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L282-L293

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
variable {Ω : Type} [Field Ω] {D : ℕ}
variable [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bounds_04a07dc5aa0b (D : ℕ) : ∃ C : ℝ, ∀ n : ℕ, 0 ≤ chiP D n ∧ chiP D n ≤ C * (n : ℝ) ^ (D + 1) ∧
    0 ≤ chiP D (n + 1) - chiP D n ∧
      (1 ≤ n → chiP D (n + 1) - chiP D n ≤ C * (n : ℝ) ^ D * Real.log (n + 1)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«bounds» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_bounds_04a07dc5aa0b
