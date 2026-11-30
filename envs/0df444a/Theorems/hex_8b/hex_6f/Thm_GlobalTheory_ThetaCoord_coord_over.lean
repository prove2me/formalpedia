-- Prove2me | Theorems.hex_8b.hex_6f.Thm_GlobalTheory_ThetaCoord_coord_over
-- name    : GlobalTheory.ThetaCoord.coord_over
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:31:47.507095+00:00
-- url     : https://prove2.me/theorems/8b6fc6b4-fc48-5af1-922f-0c93c7d2e905
-- title:
--   Theta Coord: coord over
-- statement:
--   The Theta Coord construction uses the coord over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L130-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L130-L160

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

theorem GlobalTheory.ThetaCoord.coord_over (hG : GlobalFnsSt) (P : PolAV S) {g m r N N' : ℕ} (hN : N = m ^ 2) (hN' : N' = r * m) (ho : Odd N')
    {pt : Fin (2 * g) → (T ⟶ P.A)} (h : ∀ i, pt i ^ (N' ^ 2) = 1) {ze : Γ(T.left, ⊤)ˣ} (hze : ze ^ (N' ^ 2) = 1)
    (hp : ∀ i j, WeilIs P.A P.L (N' ^ 2 : ℕ) (pt i) (pt j) (ze ^ stdSymp g i j))
    {v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ(T.left, ⊤)} (hv : IsThetaPtOver P N' (lab pt) v) :
    ∃ th', IsGenSec P.A P.L 1 th' ∧ ∀ th t (ρ : Γ(T.left, ⊤)), SecM.ofSec P.A th = ρ • SecM.ofSec P.A th' →
      IsThetaFamily P N m (fun a : Fin (2 * g) → ZMod (N' ^ 2) => lab pt a ^ r ^ 2) th t →
      ∀ (c : Fin (2 * g) → ZMod (N' ^ 2))
        (τ : LB.Gen (LB.LinComb P.L (Y := T.left) (K := Fin 1) (fun _ => (lab pt c ^ N').left) (fun _ => (N : ℤ)))),
        τ.IsGen → ∃ u : Γ(T.left, ⊤)ˣ, ∀ a, IsValueAt P.A P.L N (t a) (lab pt c ^ N') τ
          (ρ * u * (ze ^ thetaCoordExp m r a c : Γ(T.left, ⊤)ˣ) * v (thetaCoordIdx m r a c)) := by sorry
