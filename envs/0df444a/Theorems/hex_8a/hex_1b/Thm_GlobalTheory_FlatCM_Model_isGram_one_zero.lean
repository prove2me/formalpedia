-- Prove2me | Theorems.hex_8a.hex_1b.Thm_GlobalTheory_FlatCM_Model_isGram_one_zero
-- name    : GlobalTheory.FlatCM.Model.isGram_one_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:47:30.159364+00:00
-- url     : https://prove2.me/theorems/8a1bb5ef-01e5-5d97-a1be-5c268e2979b3
-- title:
--   Model: is Gram one zero
-- statement:
--   The Model construction uses the is Gram one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L102-L106

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.Model
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ}

theorem GlobalTheory.FlatCM.Model.isGram_one_zero (X : CMObj H K ρ σ₁ 1 0) : IsGram X (fun _ _ => X.hh (Sum.inl 0)) 0 := by sorry
