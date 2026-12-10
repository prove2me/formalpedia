-- Prove2me | Theorems.hex_78.hex_58.Thm_GlobalTheory_Published_PoincareDeRhamDuality_Test_elliptic
-- name    : GlobalTheory.Published.PoincareDeRhamDuality.Test.elliptic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:19:10.554476+00:00
-- url     : https://prove2.me/theorems/7858ae5e-9b86-5740-88a3-4bd1796ab18b
-- title:
--   Test: elliptic
-- statement:
--   The Test construction uses the elliptic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsPerfectOfIsDual.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsPerfectOfIsDual.lean#L57-L72

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_de.hex_c0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsPerfectOfIsDual_fc0ccd82ca571645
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoincareDeRhamDuality GlobalTheory.Published.PoincareDeRhamDuality.Test
variable (R : Type) [CommRing R]

theorem GlobalTheory.Published.PoincareDeRhamDuality.Test.elliptic (H : PoincareDeRhamDuality) (D : DualAbelianScheme) (F : AbelianDeRham.Free) (k : Type) [Field k]
    (W : WeierstrassCurve k) [W.IsElliptic] :
    ∃ (B : Over (Sp k)) (_ : GrpObj B) (P : LB ((GlobalTheory.WeierstrassCurve.ellPolAV W).A ⊗ B).left)
      (φ : HdR (GlobalTheory.WeierstrassCurve.ellPolAV W).A →ₗ[k] HdR B →ₗ[k] k),
      IsCorrForm (dp0 k) (𝟙 _) _ B P φ ∧ φ.IsPerfPair ∧ φ ≠ 0 := by sorry
