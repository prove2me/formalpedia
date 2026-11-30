-- Prove2me | Theorems.hex_b6.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_sq_val
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.exists_sq_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:16:30.658192+00:00
-- url     : https://prove2.me/theorems/b69f27f0-ceee-461b-ad29-c5f40225a1fd
-- title:
--   DVR: exists sq val
-- statement:
--   The DVR construction uses the exists sq val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/XValuePf.lean#L13-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/XValuePf.lean#L13-L74

import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
set_option maxHeartbeats 800000

theorem ReciprocityTheory.ChartRestriction.G.DVR.exists_sq_val (oa : D.OAct O) (w0 a : O) (N : ℕ) (haa : star a * a = ((N + 1 : ℕ) : O))
    (u₀ : LB.Gen (LB.LinComb D.P.L (K := Fin 4) ![(padd D.P.A (𝟙 _) (oa.onB.act w0)).left, 𝟙 D.P.A.left,
      (oa.onB.act w0).left, (toUnit D.P.A ≫ η[D.P.A]).left] ![1, -2, -1, 2])) (hu₀ : u₀.IsGen)
    (u₂ : LB.Gen (LB.LinComb D.P.L (rosatiφ D.P.A (oa.onB.act a) (oa.onB.act (star a))) rosatiε)) (hu₂ : u₂.IsGen) :
    ∃ s : LB.Gen (LB.LinComb D.P.L (K := Fin 3) ![(𝟙 D.P.A : D.P.A ⟶ D.P.A).left, (oa.onB.act a).left,
        (1 : D.P.A ⟶ D.P.A).left] ![(N + 1 : ℕ), -1, -(N : ℤ)]), s.IsGen ∧
      ∀ (T : Over (Sp R)) (ρ : T ⟶ D.P.A) (z : T.left) (J), Good D.P.L z J → val s ρ.left z J =
        val u₀ (ρ ≫ oa.onB.act a).left z J * (val u₀ ρ.left z J ^ (N + 1))⁻¹ *
          ((val₂ u₂ z J ρ (ρ ≫ oa.onB.act a ≫ oa.onB.act w0))⁻¹ *
            (cubN (cubV D.cub z J) (N + 1) 1 (ρ ≫ oa.onB.act w0) ρ)⁻¹) := by sorry
