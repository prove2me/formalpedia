-- Prove2me | Theorems.hex_75.hex_ca.Thm_GlobalTheory_GoodPoint_sec_eq_zero_of_flat
-- name    : GlobalTheory.GoodPoint.sec_eq_zero_of_flat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:28:15.242419+00:00
-- url     : https://prove2.me/theorems/75cab31f-ce10-4781-8c33-c5d81ba1e087
-- title:
--   Good Point: sec eq zero of flat
-- statement:
--   The Good Point construction uses the sec eq zero of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L48-L55

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {X Y W S₀ : Scheme.{0}} {L : LB W} {K : Type} [Fintype K]

theorem GlobalTheory.GoodPoint.sec_eq_zero_of_flat (hL : L.IsLB) {φ : K → (Y ⟶ W)} {ε : K → ℤ} (π : X ⟶ Y) [Flat π] [Surjective π]
    (s : LB.Sec (LB.LinComb L φ ε)) (h : ∀ y J, Good L y J → sval s π y J = 0) (j : K → L.ι) : s.f j = 0 := by sorry
