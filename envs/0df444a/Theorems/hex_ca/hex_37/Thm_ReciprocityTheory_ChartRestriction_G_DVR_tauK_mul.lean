-- Prove2me | Theorems.hex_ca.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tauK_mul
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.tauK_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:23:19.35213+00:00
-- url     : https://prove2.me/theorems/ca3799be-f086-5ba6-8e96-61784635aab1
-- title:
--   DVR: tau K mul
-- statement:
--   The DVR construction uses the tau K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/XValuePf.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/XValuePf.lean#L88-L95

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
variable {y : (TK R).left} {J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ

theorem ReciprocityTheory.ChartRestriction.G.DVR.tauK_mul (hB : D.TauBimult) (a a' b : D.X) :
    val (D.tau (a + a') b) (𝟙 _) y J * cubV D.cub (T := TK R) y J (cP D _ a) (cP D _ a') (cP D _ b) =
      val (D.tau a b) (𝟙 _) y J * val (D.tau a' b) (𝟙 _) y J := by sorry
