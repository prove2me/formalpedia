-- Prove2me | Theorems.hex_c6.hex_79.Thm_GlobalTheory_UU_exists_weilIs_not_inv
-- name    : GlobalTheory.UU.exists_weilIs_not_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:13.894435+00:00
-- url     : https://prove2.me/theorems/c67924df-df45-56e3-8a25-4ffaf209c6d6
-- title:
--   UU: exists weil Is not inv
-- statement:
--   The UU construction uses the exists weil Is not inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/LocalTrivialization/MulSelfEqOneOfWeilIsInv.lean#L264-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/LocalTrivialization/MulSelfEqOneOfWeilIsInv.lean#L264-L286

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_MulSelfEqOneOfWeilIsInv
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {T : Over S}

theorem GlobalTheory.UU.exists_weilIs_not_inv (hG : GlobalFnsSt) (hW : WeilSt) (hN : WeilNondegSt) {K : Type} [Field K] [IsAlgClosed K]
    (P : PolAV (Spec (CommRingCat.of K))) (rig : LB.Gen (P.L.pull (eSec P.A))) (hr : rig.IsGen)
    (c : CubicalStr P.A ⟨P.L, rig, P.isLB, hr⟩) {N : ℕ} (ho : Odd N) (hK : (N : K) ≠ 0) {x : baseOver _ ⟶ P.A}
    (hx : x ^ N = 1) (h₁ : x ≠ 1) :
    ∃ y ζ, CubWeil c N x y ζ ∧ ζ ≠ 1 ∧ WeilIs P.A P.L N x y ζ ∧ ¬ WeilIs P.A P.L N x y ζ⁻¹ := by sorry
