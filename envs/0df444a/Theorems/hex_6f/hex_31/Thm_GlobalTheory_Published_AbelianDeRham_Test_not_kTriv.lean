-- Prove2me | Theorems.hex_6f.hex_31.Thm_GlobalTheory_Published_AbelianDeRham_Test_not_kTriv
-- name    : GlobalTheory.Published.AbelianDeRham.Test.not_kTriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:18:42.182824+00:00
-- url     : https://prove2.me/theorems/6f311c88-b3fb-5773-9473-c6ea6f3eb00d
-- title:
--   Test: not k Triv
-- statement:
--   The Test construction uses the not k Triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CommAlgFunctorCohomologyTwoEqZeroOfIsInitial.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/CommAlgFunctorCohomologyTwoEqZeroOfIsInitial.lean#L100-L112

import Mathlib
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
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
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRham GlobalTheory.Published.AbelianDeRham.Test
variable (R : Type) [CommRing R]

theorem GlobalTheory.Published.AbelianDeRham.Test.not_kTriv (H : AbelianDeRham) (k : Type) [Field k] (W : WeierstrassCurve k) [W.IsElliptic] :
    ¬ ReciprocityTheory.ChartRestriction.G.Out.KTriv (GlobalTheory.WeierstrassCurve.ellPolAV W).A
      (ReciprocityTheory.ChartRestriction.G.Out.Inh.trivLB _) := by sorry
