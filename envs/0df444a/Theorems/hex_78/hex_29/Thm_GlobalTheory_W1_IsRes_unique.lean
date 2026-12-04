-- Prove2me | Theorems.hex_78.hex_29.Thm_GlobalTheory_W1_IsRes_unique
-- name    : GlobalTheory.W1.IsRes.unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:30.483588+00:00
-- url     : https://prove2.me/theorems/7829d20c-5db3-51c7-bb81-557527e9bee6
-- title:
--   Is Res: unique
-- statement:
--   The Is Res construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FracZeroOfPos.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FracZeroOfPos.lean#L67-L72

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_84.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FracZeroOfPos
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.W1
variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] {d : ℕ}
open GlobalTheory.W1.IsRes
variable {B : Type} [CommRing B] [Algebra ℂ B] {s : Fin d → B} {e : B →ₐ[ℂ] MvPowerSeries (Fin d) ℂ}
  {ρ : LC s (Om ℂ B d) →ₗ[ℂ] ℂ}

theorem GlobalTheory.W1.IsRes.unique {ρ' : LC s (Om ℂ B d) →ₗ[ℂ] ℂ} (hρ : IsRes s e ρ) (hρ' : IsRes s e ρ') : ρ = ρ' := by sorry
