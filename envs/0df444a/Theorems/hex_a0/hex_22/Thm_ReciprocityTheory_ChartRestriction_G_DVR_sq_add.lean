-- Prove2me | Theorems.hex_a0.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sq_add
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.sq_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:58:45.128429+00:00
-- url     : https://prove2.me/theorems/a022ac20-7ea2-40c0-a3e2-b03ced86d908
-- title:
--   DVR: sq add
-- statement:
--   The DVR construction uses the sq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L109-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEPf.lean#L109-L157

import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
set_option maxHeartbeats 800000

theorem ReciprocityTheory.ChartRestriction.G.DVR.sq_add (hG : GlobalFnsSt) (f g : D.P.A ⟶ D.P.A) [IsMonHom f] [IsMonHom g] (N : ℕ) (hfg : g ≫ f = 𝟙 D.P.A ^ (N + 1))
    (u₂ : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A g f) rosatiε)) (hu₂ : u₂.IsGen)
    (n₂ : LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u₂ (zero2 D.P.A)) (LB.oneGen D.P.L))
    (s : LB.Gen (LB.LinComb D.P.L (K := Fin 3) ![(𝟙 D.P.A : D.P.A ⟶ D.P.A).left, g.left, (1 : D.P.A ⟶ D.P.A).left]
      ![(N + 1 : ℕ), -1, -(N : ℤ)])) (hs : s.IsGen)
    (s₁ : ∀ (y : (𝟙_ (Over (Sp R))).left) J, Good D.P.L y J → val s (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A).left y J = 1)
    {T : Over (Sp R)} {z : T.left} {J} (hJ : Good D.P.L z J) (x m : T ⟶ D.P.A) :
    val s (x * m).left z J * (val₂ u₂ z J x (m ≫ g) * cubN (th D z J) (N + 1) 1 m x) =
      val s x.left z J * val s m.left z J := by sorry
