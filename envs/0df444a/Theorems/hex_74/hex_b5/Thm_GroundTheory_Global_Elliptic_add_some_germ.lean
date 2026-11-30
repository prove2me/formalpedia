-- Prove2me | Theorems.hex_74.hex_b5.Thm_GroundTheory_Global_Elliptic_add_some_germ
-- name    : GroundTheory.Global.Elliptic.add_some_germ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:21.831974+00:00
-- url     : https://prove2.me/theorems/74b5e6a8-6308-58af-8949-a65afaf140bb
-- title:
--   Elliptic: add some germ
-- statement:
--   The Elliptic construction uses the add some germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L117-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L117-L161

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {W : WeierstrassCurve ℂ}

theorem GroundTheory.Global.Elliptic.add_some_germ {x₁ y₁ x₂ y₂ x₃ y₃ : ℂ → ℂ} (m₁ : Meromorphic x₁) (n₁ : Meromorphic y₁)
    (m₂ : Meromorphic x₂) (n₂ : Meromorphic y₂) (m₃ : Meromorphic x₃) (n₃ : Meromorphic y₃)
    {h₁ : (W.baseChange MeroField).toAffine.Nonsingular (germ x₁) (germ y₁)}
    {h₂ : (W.baseChange MeroField).toAffine.Nonsingular (germ x₂) (germ y₂)}
    {h₃ : (W.baseChange MeroField).toAffine.Nonsingular (germ x₃) (germ y₃)}
    (hx : germ x₁ ≠ germ x₂)
    (hpt : ∀ᶠ z in codiscrete ℂ, ∃ (k₁ : W.toAffine.Nonsingular (x₁ z) (y₁ z))
      (k₂ : W.toAffine.Nonsingular (x₂ z) (y₂ z)) (k₃ : W.toAffine.Nonsingular (x₃ z) (y₃ z)),
      Point.some _ _ k₁ + Point.some _ _ k₂ = Point.some _ _ k₃) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by sorry
