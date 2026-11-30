-- Prove2me | Theorems.hex_95.hex_79.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_pullSecs_fe__2268c046654f
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_DVR_pullSecs_fe__2268c046654f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:06:17.251056+00:00
-- url     : https://prove2.me/theorems/9579a749-6bf7-48ed-821d-a9c2cf928bc8
-- title:
--   P2 M Reciprocity Theory Chart Restriction G DVR pull Secs fe  2268c046654f: P2 M Reciprocity Theory Chart Restriction G DVR pull Secs fe  2268c046654f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G DVR pull Secs fe  2268c046654f construction uses the P2 M Reciprocity Theory Chart Restriction G DVR pull Secs fe  2268c046654f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEInst.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/PullFEInst.lean#L14-L38

import Definitions.hex_54.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGen
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_5e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEInst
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
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  (D : DegData V (maximalIdeal V)) (F : Type) [Field F] [Algebra (FractionRing V) F]

theorem P2M_ReciprocityTheory_ChartRestriction_G_DVR_pullSecs_fe__2268c046654f (hGF : GlobalFnsSt) {O : Type} [CommRing O] [StarRing O]
    [Module O D.toPre.X] (hL : D.toPre.P.L.IsLB) (oa : D.toPre.OAct O) (w0 : O) (hΨ : Geo.Tor.TraceFormTwistIso D.toPre oa w0)
    (uΨ : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 4)
      ![(padd D.toPre.P.A (𝟙 _) (oa.onB.act w0)).left, 𝟙 D.toPre.P.A.left, (oa.onB.act w0).left,
        (toUnit D.toPre.P.A ≫ η[D.toPre.P.A]).left] ![1, -2, -1, 2]))
    (huΨ : uΨ.IsGen) (a : O) (N : ℕ) (hN : a * star a = (N : O)) (hN1 : 1 ≤ N) (k : ℕ)
    (s : Fam D.toPre F k) :
    DegPre.FamFE D.toPre F (k * N) (pullSecs D F hL oa w0 uΨ huΨ a N hN hN1 k s) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«DVR».«pullSecs_fe'» := P2M_ReciprocityTheory_ChartRestriction_G_DVR_pullSecs_fe__2268c046654f
