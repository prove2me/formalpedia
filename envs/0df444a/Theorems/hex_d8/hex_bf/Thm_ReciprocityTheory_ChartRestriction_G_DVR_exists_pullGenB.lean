-- Prove2me | Theorems.hex_d8.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_pullGenB
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.exists_pullGenB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:11:19.364799+00:00
-- url     : https://prove2.me/theorems/d8bf5dd5-017a-5600-8f58-3cc9feca8b68
-- title:
--   DVR: exists pull Gen B
-- statement:
--   The DVR construction uses the exists pull Gen B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullGenPf.lean#L118-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullGenPf.lean#L118-L170

import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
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

theorem ReciprocityTheory.ChartRestriction.G.DVR.exists_pullGenB (hG : GlobalFnsSt) (oa : D.OAct O) (w0 : O) (hw : TraceFormTwistIso D oa w0) (a : O) (N : ℕ) (hN : 1 ≤ N)
    (haa : star a * a = (N : O)) (k : ℕ) (χ : D.X) :
    ∃ e : LB.Gen (LB.LinComb D.P.L (K := Fin 8) ![D.famφB (star a • χ) 0, D.famφB (star a • χ) 1, D.famφB (star a • χ) 2,
        D.famφB (star a • χ) 3, (oa.onB.act a).left ≫ D.famφB χ 0, (oa.onB.act a).left ≫ D.famφB χ 1,
        (oa.onB.act a).left ≫ D.famφB χ 2, (oa.onB.act a).left ≫ D.famφB χ 3]
        ![((k * N : ℕ) : ℤ) - 1, 1, -1, 1, -((k : ℤ) - 1), -1, 1, -1]), e.IsGen ∧
      ∀ (T : Over (Sp R)) (z : T.left) (J), Good D.P.L z J →
        val e (1 : T ⟶ D.P.A).left z J = val (L := D.P.L) (φ := fun _ : PUnit => eSec D.P.A) (ε := fun _ => 1) D.rig
          T.hom z J ^ (k * (N - 1)) := by sorry
