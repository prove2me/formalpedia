-- Prove2me | Theorems.hex_6b.hex_82.Thm_GroundTheory_Global_Elliptic_affinePoint_add
-- name    : GroundTheory.Global.Elliptic.affinePoint_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:45:11.793132+00:00
-- url     : https://prove2.me/theorems/6b82b734-790c-51c8-a3d1-39a8ce9e9b7b
-- title:
--   Elliptic: affine Point add
-- statement:
--   The Elliptic construction uses the affine Point add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L230-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticAlgebraicPoints.lean#L230-L246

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
variable (L : PeriodPair)

theorem GroundTheory.Global.Elliptic.affinePoint_add {t₁ s₁ t₂ s₂ : ℂ} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) (h₃ : t₁ + t₂ ≠ 0)
    (hx : (germ fun z ↦ ℘[L] (t₁ * z + s₁)) ≠ germ fun z ↦ ℘[L] (t₂ * z + s₂)) :
    affinePoint L t₁ s₁ h₁ + affinePoint L t₂ s₂ h₂ = affinePoint L (t₁ + t₂) (s₁ + s₂) h₃ := by sorry
