-- Prove2me | Theorems.hex_a9.hex_f6.Thm_GlobalTheory_ProjVar_Var_exists_spread
-- name    : GlobalTheory.ProjVar.Var.exists_spread
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:54:25.418504+00:00
-- url     : https://prove2.me/theorems/a9f61ea4-b8fb-5182-9dcf-c78809243fdf
-- title:
--   Var: exists spread
-- statement:
--   The Var construction uses the exists spread property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceComplexPointsOfProjVariety.lean#L415-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/T2SpaceComplexPointsOfProjVariety.lean#L415-L442

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProjVar
variable {F : Type} [Field F]
open GlobalTheory.ProjVar.Var
variable (Y : Var F) (σ : F →+* ℂ)
variable {Y σ}
variable {y : Y.pts σ} {f f' : Y.FnC σ} {c c' : ℂ}

theorem GlobalTheory.ProjVar.Var.exists_spread {x : Y.X} (a : CxExt σ (Y.X.presheaf.stalk x)) :
    ∃ (U : Y.X.Opens) (A : Y.pts σ → ℂ), x ∈ U ∧ (Y.an σ).HoloOn (ptsIn Y.str σ U) A ∧
      ∀ z ∈ ptsIn Y.str σ U, ∃ a', germIncl z a' = CxExt.map σ (Y.stalkIncl x) a ∧
        germEv z a' = A z := by sorry
