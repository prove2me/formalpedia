-- Prove2me | Theorems.hex_ae.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_symLift_geo
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.symLift_geo
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:54:26.26312+00:00
-- url     : https://prove2.me/theorems/aede86db-c841-523f-91be-af47c48cc1bc
-- title:
--   Tor: sym Lift geo
-- statement:
--   The Tor construction uses the sym Lift geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ThMonoidFirstComponent.lean#L208-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ThMonoidFirstComponent.lean#L208-L262

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {T T' : Over S} (σ : T' ⟶ T) (z : T'.left)
  (J : (T'.left ⟶ A.left) → L.L.ι)
variable {σ z J} (hJ : Good L.L z J) {k : ℕ} {x x' : T ⟶ A} {g g' : Th (T' ⟶ A) (T'.left.presheaf.stalk z)ˣ}
include hJ

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.symLift_geo (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {K₁ : Type} [Fintype K₁] {φ₁ : K₁ → (A.left ⟶ A.left)}
    {ε₁ : K₁ → ℤ} (ν : LB.Gen (LB.LinComb L.L φ₁ ε₁)) (hν : ν.IsGen)
    (hF₁ : ∀ {T : Over S} (y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U), ∏ i, h (y.left ≫ φ₁ i) ^ ε₁ i =
      h y.left * (h y⁻¹.left)⁻¹) {kz : ℤ} (hk : kz = k) {n : ℕ} {W : ThetaGrp A L.L kz T} (h : SymLift A L.L kz n x W)
    (hn : x ^ n = 1) : IsGeo σ z J k x ⟨σ ≫ x, fun y => val (L := L.L) (φ := ![(snd T A).left, (translPt A W.pt).left])
      (ε := ![kz, -kz]) W.φ (lift σ y).left z J⟩ ∧ Th.Sym (fun y => val ν y.left z J ^ k) n ⟨σ ≫ x, fun y =>
      val (L := L.L) (φ := ![(snd T A).left, (translPt A W.pt).left]) (ε := ![kz, -kz]) W.φ (lift σ y).left z J⟩ := by sorry
