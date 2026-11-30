-- Prove2me | Theorems.hex_bf.hex_cf.Thm_GlobalTheory_T_maximalIdeal_affineOpen_eq_vanishing_uniformisationPoint
-- name    : GlobalTheory.T.maximalIdeal_affineOpen_eq_vanishing_uniformisationPoint
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:21:49.806125+00:00
-- url     : https://prove2.me/theorems/bfcf3031-9615-53e4-b517-8bf3e06f8be6
-- title:
--   T: maximal Ideal affine Open eq vanishing uniformisation Point
-- statement:
--   The T construction uses the maximal Ideal affine Open eq vanishing uniformisation Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealAffineOpenEqVanishingUniformisationPStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealAffineOpenEqVanishingUniformisationPStatement.lean#L8-L9

import Mathlib
import Definitions.hex_cc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealAffineOpenEqVanishingUniformisationP
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_35.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealAffineOpenEqVanishingUniformisationPStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.maximalIdeal_affineOpen_eq_vanishing_uniformisationPoint : ∀ (A : Over (Sp ℂ)) [GrpObj A] (g : ℕ) (L : LB A.left) (u : HolUnif A L g), IsAbelianScheme A → ∀ (U : A.left.Opens), IsAffineOpen U → ∀ m : Ideal Γ(A.left, U), m.IsMaximal → ∃ z ∈ pre u.ex U, ∀ b, b ∈ m ↔ val u.ex U b z = 0 := by sorry
