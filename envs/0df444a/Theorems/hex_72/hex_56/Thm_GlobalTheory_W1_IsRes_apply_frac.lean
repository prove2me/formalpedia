-- Prove2me | Theorems.hex_72.hex_56.Thm_GlobalTheory_W1_IsRes_apply_frac
-- name    : GlobalTheory.W1.IsRes.apply_frac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:06.615335+00:00
-- url     : https://prove2.me/theorems/7256614e-376e-59d8-bf75-3775250e0da6
-- title:
--   Is Res: apply frac
-- statement:
--   The Is Res construction uses the apply frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FracZeroOfPos.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FracZeroOfPos.lean#L63-L65

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_84.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FracZeroOfPos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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

theorem GlobalTheory.W1.IsRes.apply_frac (hρ : IsRes s e ρ) (k : ℕ) (h : B) :
    ρ (frac s (h • exteriorPower.ιMulti B d fun j => D ℂ B (s j)) (k + 1)) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ => k) (e h) := by sorry
