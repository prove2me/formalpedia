-- Prove2me | Theorems.hex_81.hex_cf.Thm_GlobalTheory_ThetaCoord_exists_basis_field
-- name    : GlobalTheory.ThetaCoord.exists_basis_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:04:53.533133+00:00
-- url     : https://prove2.me/theorems/81cf7ec5-871d-597a-90f0-d6a9c0e48b45
-- title:
--   Theta Coord: exists basis field
-- statement:
--   The Theta Coord construction uses the exists basis field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L323-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/IsVVGenOfIsThetaFamily.lean#L323-L348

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

theorem GlobalTheory.ThetaCoord.exists_basis_field (hLaw : Laws) {g m r N N' : ℕ} (hN : N = m ^ 2) (hN' : N' = r * m) {K : Type} [Field K]
    [IsAlgClosed K] (ho : Odd N') (hK : (N' : K) ≠ 0) (hm : 0 < m) {P : PolAV (Spec (CommRingCat.of K))} (hg : P.g = g)
    {ze : Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)ˣ} (lev : Level P (N' ^ 2) ze) {th t}
    (hth : IsGenSec P.A P.L 1 th) (ht : IsThetaFamily P N m (fun a => levelPoint lev hg a ^ r ^ 2) th t) :
    Submodule.span Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) (Set.range fun a => SecM.ofSec P.A (t a)) = ⊤ ∧
    ∃ B : Module.Basis (Fin (2 * g) → Fin m) Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
        (SecM P.A P.L N (baseOver (Spec (CommRingCat.of K)))),
      (∀ e, B e = SecM.ofSec P.A (t fun i => (e i : ℕ))) ∧
      ∀ a, SecM.ofSec P.A (t a) =
        (ze ^ thetaRelExp (M := N' ^ 2) m r (fun i => ((a i).val % m : ℕ)) (fun i => ((a i).val / m : ℕ)))⁻¹ •
          B fun i => ⟨(a i).val % m, Nat.mod_lt _ hm⟩ := by sorry
