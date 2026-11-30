-- Prove2me | Theorems.hex_67.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_adv_add
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.adv_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:17:26.262047+00:00
-- url     : https://prove2.me/theorems/67482f67-8f12-5bf1-a502-eb2e4c535c69
-- title:
--   Tor: adv add
-- statement:
--   The Tor construction uses the adv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L128-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/CubicalLawRight.lean#L128-L142

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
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
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) (hp : Function.Surjective (powObj A 3).hom.appTop.hom)
  {O : Type} [CommRing O] [StarRing O] (o : OAct O A) {K : Type} [Fintype K] {φ : O → K → ((A ⊗ A).left ⟶ A.left)} {ε : K → ℤ}
  (w : ∀ a, LB.Gen (LB.LinComb L.L (φ a) ε)) (hw : ∀ a, (w a).IsGen)
  (hW : ∀ a {T : Over S} (x y : T ⟶ A) (U : Type) [CommGroup U] (h : (T.left ⟶ A.left) → U),
    ∏ i, h ((lift x y).left ≫ φ a i) ^ ε i = h (x * (y ≫ o.act (star a))).left * (h x.left)⁻¹ *
      (h (y ≫ o.act (star a)).left)⁻¹ * ((h ((x ≫ o.act a) * y).left)⁻¹ * h (x ≫ o.act a).left * h y.left))
  {T : Over S} {z : T.left} {J : (T.left ⟶ A.left) → L.L.ι} (hJ : Good L.L z J)
  (h1 : ∀ a, val₂ (w a) z J (1 : T ⟶ A) 1 = 1)
include c hp hw hW hJ h1
attribute [local semireducible] cubG cubφ cubε

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.adv_add (a b : O) (x x' y : T ⟶ A) :
    val₂ (w (a + b)) z J x y * cubV c z J (x ≫ o.act a) (x ≫ o.act b) y =
      val₂ (w a) z J x y * val₂ (w b) z J x y * cubV c z J x (y ≫ o.act (star a)) (y ≫ o.act (star b)) := by sorry
