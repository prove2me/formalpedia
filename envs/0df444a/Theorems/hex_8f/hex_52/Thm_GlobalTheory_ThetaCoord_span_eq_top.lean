-- Prove2me | Theorems.hex_8f.hex_52.Thm_GlobalTheory_ThetaCoord_span_eq_top
-- name    : GlobalTheory.ThetaCoord.span_eq_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:31:50.368126+00:00
-- url     : https://prove2.me/theorems/8f527e24-d32b-5348-97ba-604a97dcb97f
-- title:
--   Theta Coord: span eq top
-- statement:
--   The Theta Coord construction uses the span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L258-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L258-L291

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

theorem GlobalTheory.ThetaCoord.span_eq_top (hLaw : Laws) {K : Type} [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) {m N : ℕ}
    (hN : N = m ^ 2) (hK : (N : K) ≠ 0) {I : Type} {x : I → (baseOver _ ⟶ P.A)}
    (hx : ∀ y : baseOver _ ⟶ P.A, y ^ N = 1 → ∃ i, x i = y) {th t} (hth : IsGenSec P.A P.L 1 th)
    (H : IsThetaFamily P N m x th t) :
    Submodule.span Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) (Set.range fun i => SecM.ofSec P.A (t i)) = ⊤ := by sorry
