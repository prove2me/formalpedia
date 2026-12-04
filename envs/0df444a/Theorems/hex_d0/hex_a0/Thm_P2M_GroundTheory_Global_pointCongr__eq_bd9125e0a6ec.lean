-- Prove2me | Theorems.hex_d0.hex_a0.Thm_P2M_GroundTheory_Global_pointCongr__eq_bd9125e0a6ec
-- name    : P2M_GroundTheory_Global_pointCongr__eq_bd9125e0a6ec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:10:43.444657+00:00
-- url     : https://prove2.me/theorems/d0a0075f-42d2-5356-8222-b8bf58f7ff1b
-- title:
--   P2 M Ground Theory Global point Congr  eq bd9125e0a6ec: P2 M Ground Theory Global point Congr  eq bd9125e0a6ec
-- statement:
--   The P2 M Ground Theory Global point Congr  eq bd9125e0a6ec construction uses the P2 M Ground Theory Global point Congr  eq bd9125e0a6ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionComp.lean#L123-L127

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)

theorem P2M_GroundTheory_Global_pointCongr__eq_bd9125e0a6ec {F : Type*} [Field F] [DecidableEq F]
    {V₁ V₂ V₃ V₄ : WeierstrassCurve F} (h₁ : V₁ = V₂) (h₂ : V₂ = V₃) (h₃ : V₃ = V₄)
    (h₄ : V₁ = V₄) (P : V₁.toAffine.Point) :
    pointCongr h₃ (pointCongr h₂ (pointCongr h₁ P)) = pointCongr h₄ P := by sorry

alias «GroundTheory».«Global».«pointCongr₃_eq» := P2M_GroundTheory_Global_pointCongr__eq_bd9125e0a6ec
