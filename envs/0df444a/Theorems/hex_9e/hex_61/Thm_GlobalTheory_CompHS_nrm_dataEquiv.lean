-- Prove2me | Theorems.hex_9e.hex_61.Thm_GlobalTheory_CompHS_nrm_dataEquiv
-- name    : GlobalTheory.CompHS.nrm_dataEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:03:55.354705+00:00
-- url     : https://prove2.me/theorems/9e612b88-c9b8-581e-a38f-9bc388e685ca
-- title:
--   Comp HS: nrm data Equiv
-- statement:
--   The Comp HS construction uses the nrm data Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsResolProjSpace.lean#L438-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsResolProjSpace.lean#L438-L441

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.ChowHt
open GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped Matrix ComplexOrder
variable {F : Type} [Field F] [NumberField F]
variable (G : Geo F) (T : ℕ) (hT : G.D + 1 ≤ T) {S : ℕ → Type} [∀ j, AddCommGroup (S j)] [∀ j, Module F (S j)]
  [∀ j, Module (𝓞 F) (S j)] [∀ j, IsScalarTower (𝓞 F) F (S j)] (ψ : ∀ j, S j →ₗ[F] G.Sec j)
  (hψ : ∀ j, Function.Injective (ψ j)) {Nm : ∀ j, (F →+* ℂ) → S j → ℝ} {M : ∀ j, Submodule (𝓞 F) (S j)}
  (hM : ∀ j, j ≤ T → Nonempty (LatFrame (Nm j) (M j))) (hle : ∀ j ≤ T, G.global j ≤ LinearMap.range (ψ j))
  (h0 : LinearMap.range (ψ 0) ≤ G.global 0) (k : Consts)

theorem GlobalTheory.CompHS.nrm_dataEquiv {j : ℕ} (hj : j ≤ T) (σ : F →+* ℂ) (s : S j) :
    ((dataOf G T hT ψ hψ hM hle h0 k).nm j).nrm σ (dataEquiv G T hT ψ hψ hM hle h0 k hj s) = Nm j σ s := by sorry
