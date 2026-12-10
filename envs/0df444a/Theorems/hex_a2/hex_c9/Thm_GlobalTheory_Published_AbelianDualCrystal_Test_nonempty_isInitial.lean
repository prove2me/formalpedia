-- Prove2me | Theorems.hex_a2.hex_c9.Thm_GlobalTheory_Published_AbelianDualCrystal_Test_nonempty_isInitial
-- name    : GlobalTheory.Published.AbelianDualCrystal.Test.nonempty_isInitial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:16:51.487495+00:00
-- url     : https://prove2.me/theorems/a2c9c1b8-3d61-501e-a0ad-f7f413fef571
-- title:
--   Test: nonempty is Initial
-- statement:
--   The Test construction uses the nonempty is Initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/H2EqZeroOfIsInitial.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/H2EqZeroOfIsInitial.lean#L128-L137

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3a.hex_4b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__H2EqZeroOfIsInitial_a099402f48b71dc4
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDualCrystal GlobalTheory.Published.AbelianDualCrystal.Test
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I} {π : R →+* R₀}

theorem GlobalTheory.Published.AbelianDualCrystal.Test.nonempty_isInitial (hκ : IsNilDP κ) (hπ : Function.Surjective π) (hI : RingHom.ker π = I) :
    Nonempty (Limits.IsInitial (baseThick hκ hπ hI)) := by sorry
