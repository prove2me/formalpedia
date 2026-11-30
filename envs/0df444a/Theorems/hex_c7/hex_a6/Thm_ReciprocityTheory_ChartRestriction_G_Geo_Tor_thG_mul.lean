-- Prove2me | Theorems.hex_c7.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_thG_mul
-- name    : ReciprocityTheory.ChartRestriction.G.Geo.Tor.thG_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:44:22.404859+00:00
-- url     : https://prove2.me/theorems/c7a694b1-1184-49c7-8f79-da4b675f9831
-- title:
--   Tor: th G mul
-- statement:
--   The Tor construction uses the th G mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/WeilRos.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/WeilRos.lean#L69-L80

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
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
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L)

theorem ReciprocityTheory.ChartRestriction.G.Geo.Tor.thG_mul (hG : GlobalFnsSt) (hA : IsAbelianScheme A) {k : ℕ} {T : Over S} (W W' : ThetaGrp A L.L k T)
    (hW : W.pt ^ k = 1) (hW' : W'.pt ^ k = 1) {T' : Over S} (σ : T' ⟶ T) (y : T' ⟶ A) {z : T'.left} {J} (hJ : Good L.L z J) :
    val (LB.mulGen L.L _ _ _ _ (thG W) (LB.pullGen L.L _ _ (thG W') (translT A W.pt).left)) (lift σ y).left z J =
      val (thG W) (lift σ 1).left z J * cubN (cubV c z J) k 1 (σ ≫ W.pt) y *
        (val (thG W') (lift σ 1).left z J * cubN (cubV c z J) k 1 (σ ≫ W'.pt) ((σ ≫ W.pt) * y)) := by sorry
