-- Prove2me | Theorems.hex_5d.hex_2f.Thm_GlobalTheory_FlatCM_Model_index_one_zero
-- name    : GlobalTheory.FlatCM.Model.index_one_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:47:59.152486+00:00
-- url     : https://prove2.me/theorems/5d2fdad7-592a-59bc-97ac-0b318c13e231
-- title:
--   Model: index one zero
-- statement:
--   The Model construction uses the index one zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsGramOneZero.lean#L122-L134

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.FlatCM.Model.index_one_zero (h : IdealSt) (hH : GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H) (X : CMObj H K ρ σ₁ 1 0) :
    ∃ 𝔫 : Ideal (𝓞 E), 𝔫 * 𝔫.map (H.bar : 𝓞 E →+* 𝓞 E) = Ideal.span {X.hh (Sum.inl 0)} ∧
      ∀ (FP : GenFib (X.A true).pol) (FB : GenFib X.B.pol) (M : (Fin FP.P₀.g → K) →ₗ[K] (Fin FB.P₀.g → K)),
        FP.IsDiffOf FB (phiP X 0) M → GenFib (X.A false).pol → ∀ τ : 𝓞 E →+* 𝓞 K, τ H.rt = ρ →
          idx K 1 (FB.eigLat X.B.t.act τ) (subP FP FB (fun _ => M) τ) = 𝔫.map τ := by sorry
