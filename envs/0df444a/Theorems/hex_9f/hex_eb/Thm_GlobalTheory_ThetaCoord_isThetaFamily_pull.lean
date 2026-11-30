-- Prove2me | Theorems.hex_9f.hex_eb.Thm_GlobalTheory_ThetaCoord_isThetaFamily_pull
-- name    : GlobalTheory.ThetaCoord.isThetaFamily_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:09:29.704343+00:00
-- url     : https://prove2.me/theorems/9feb4617-39ac-46aa-911b-1338c2a1602f
-- title:
--   Theta Coord: is Theta Family pull
-- statement:
--   The Theta Coord construction uses the is Theta Family pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L42-L49

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}

theorem GlobalTheory.ThetaCoord.isThetaFamily_pull {P : PolAV S} {N m : ℕ} {I : Type} {x : I → (T ⟶ P.A)} {th t}
    (H : IsThetaFamily P N m x th t) (h : T' ⟶ T) :
    IsThetaFamily P N m (fun i => h ≫ x i) (pullS P.A 1 h th) (fun i => pullS P.A N h (t i)) := by sorry
