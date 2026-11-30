-- Prove2me | Theorems.hex_b5.hex_73.Thm_GlobalTheory_T_holomorphicUniformisation_tangent_unimodular_riemannForm
-- name    : GlobalTheory.T.holomorphicUniformisation_tangent_unimodular_riemannForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:42:22.53793+00:00
-- url     : https://prove2.me/theorems/b57369b9-943e-5b61-95e3-b46a0b0f7aeb
-- title:
--   T: holomorphic Uniformisation tangent unimodular riemann Form
-- statement:
--   The T construction uses the holomorphic Uniformisation tangent unimodular riemann Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/HolomorphicUniformisationTangentUnimodularRiemanStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/HolomorphicUniformisationTangentUnimodularRiemanStatement.lean#L8-L9

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_d0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformisationTangentUnimodularRiemanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane

theorem GlobalTheory.T.holomorphicUniformisation_tangent_unimodular_riemannForm : ThetaUnifAV → ∀ (P : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L P.g), (∀ v, IsTangent v → ∃! w, u.IsDiff w v) ∧ (∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) ∧ ∀ (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u.Λ → ℂ), u.IsAH Hm χ → ∃ Ef : LinearMap.BilinForm ℤ u.Λ, (∀ a b : u.Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) ∧ Function.Bijective Ef := by sorry
