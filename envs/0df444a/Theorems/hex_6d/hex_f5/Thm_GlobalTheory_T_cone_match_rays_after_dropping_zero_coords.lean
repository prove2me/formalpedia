-- Prove2me | Theorems.hex_6d.hex_f5.Thm_GlobalTheory_T_cone_match_rays_after_dropping_zero_coords
-- name    : GlobalTheory.T.cone_match_rays_after_dropping_zero_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:14:15.730041+00:00
-- url     : https://prove2.me/theorems/6df5ca31-b7ad-5772-b561-58a1ecafa892
-- title:
--   T: cone match rays after dropping zero coords
-- statement:
--   The T construction uses the cone match rays after dropping zero coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMatchRaysAfterDroppingZeroCoordsStatement.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMatchRaysAfterDroppingZeroCoordsStatement.lean#L8-L17

import Mathlib
import Definitions.hex_6f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMatchRaysAfterDroppingZeroCoords
import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMatchRaysAfterDroppingZeroCoordsStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_match_rays_after_dropping_zero_coords : ∀ {X : Type} [AddCommGroup X] {m₀ : ℕ} (p : Fin m₀ → LinearMap.BilinForm ℤ X) (t : Fin m₀ → ℝ), (∀ i, 0 ≤ t i) →
  LinearIndependent ℤ (fun i : {i // 0 < t i} => p i) →
  ∀ β : LinearMap.BilinForm ℤ X, toReal β = ∑ i, t i • toReal (p i) →
  ∀ (m : ℕ) (δ : Fin m → LinearMap.BilinForm ℤ X), LinearIndependent ℤ δ →
  ∀ c : Fin m → ℝ, (∀ j, 0 ≤ c j) → toReal β = ∑ j, c j • toReal (δ j) →
  (∀ i, 0 < t i → InRCone δ (p i)) →
  (∀ j, 0 < c j → ∃ a : Fin m₀ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, t i = 0 → a i = 0) ∧ toReal (δ j) = ∑ i, a i • toReal (p i)) →
  (∀ i, 0 < t i → ∃ j, 0 < c j ∧ ∃ d : ℝ, 0 < d ∧ toReal (p i) = d • toReal (δ j)) ∧
    (∀ j, 0 < c j → ∃ i, 0 < t i ∧ ∃ d : ℝ, 0 < d ∧ toReal (p i) = d • toReal (δ j) ∧ c j = t i * d) := by sorry
