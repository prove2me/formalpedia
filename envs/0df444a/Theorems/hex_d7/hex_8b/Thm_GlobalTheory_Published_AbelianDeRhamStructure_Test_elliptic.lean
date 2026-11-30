-- Prove2me | Theorems.hex_d7.hex_8b.Thm_GlobalTheory_Published_AbelianDeRhamStructure_Test_elliptic
-- name    : GlobalTheory.Published.AbelianDeRhamStructure.Test.elliptic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:58.261425+00:00
-- url     : https://prove2.me/theorems/d78b2073-ee39-511f-b051-a9448f1ed31b
-- title:
--   Test: elliptic
-- statement:
--   The Test construction uses the elliptic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/OfAbelianDeRham.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/OfAbelianDeRham.lean#L72-L84

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_91.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__OfAbelianDeRham_424001a037b52c35
import Theorems.hex_73.hex_6e.Thm_GlobalTheory_Published_AbelianDeRham_Test_elliptic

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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRhamStructure GlobalTheory.Published.AbelianDeRhamStructure.Test
variable {R : Type} [CommRing R]

theorem GlobalTheory.Published.AbelianDeRhamStructure.Test.elliptic (H : AbelianDeRhamStructure) (k : Type) [Field k] (W : WeierstrassCurve k) [W.IsElliptic] :
    (∀ p : PrimeSpectrum k, Module.rankAtStalk (primDR (GlobalTheory.WeierstrassCurve.ellPolAV W).A) p = 2) ∧
    (∀ p : PrimeSpectrum k, Module.rankAtStalk (PrimitiveSubmodule (GlobalTheory.WeierstrassCurve.ellPolAV W).A) p = 1) ∧
    Module.finrank k (SecondDeRham ((GlobalTheory.WeierstrassCurve.ellPolAV W).A.hom ≫ 𝟙 _)) = 1 := by sorry
