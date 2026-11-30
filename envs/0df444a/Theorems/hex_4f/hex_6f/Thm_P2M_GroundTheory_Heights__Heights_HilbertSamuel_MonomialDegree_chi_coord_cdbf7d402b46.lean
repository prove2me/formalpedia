-- Prove2me | Theorems.hex_4f.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_chi_coord_cdbf7d402b46
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_chi_coord_cdbf7d402b46
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:23:14.648612+00:00
-- url     : https://prove2.me/theorems/4f6f535c-b2fd-5b31-aa62-64142f49699c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree chi coord cdbf7d402b46: P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree chi coord cdbf7d402b46
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree chi coord cdbf7d402b46 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Monomial Degree chi coord cdbf7d402b46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L235-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PMonomialDegree.lean#L235-L280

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_chi_coord_cdbf7d402b46 {x : Ix (Fin (D + 1)) → Ω} (hx : coordIdeal ℤ x = ⊥) (n : ℕ) :
    chi x (fsMetric (Ix (Fin (D + 1)))) (gaussMeasure (Ix (Fin (D + 1)))) n = chiP D n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«MonomialDegree».«chi_coord» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_chi_coord_cdbf7d402b46
