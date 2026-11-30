-- Prove2me | Theorems.hex_a3.hex_e8.Thm_GlobalTheory_FrameAdjUp_val_ad
-- name    : GlobalTheory.FrameAdjUp.val_ad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:36:04.884833+00:00
-- url     : https://prove2.me/theorems/a3e8161a-052f-55e9-8add-9b035a39e366
-- title:
--   Frame Adj Up: val ad
-- statement:
--   The Frame Adj Up construction uses the val ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameAdjointnessSeriesOfPullback.lean#L197-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameAdjointnessSeriesOfPullback.lean#L197-L226

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameAdjUp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {B B' : Scheme.{0}} {t : SAB H B} {t' : SAB H B'} {f : B' ⟶ B} (mp : SABMap t' t f)

theorem GlobalTheory.FrameAdjUp.val_ad (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (w : LB.Iso t'.PP.L (t.PP.L.pull mp.φ)) (hw : w.IsGen)
    (a : 𝓞 E) (v' : LB.Gen (LB.LinComb t'.PP.L (adφ t' a) adε)) (hv' : v'.IsGen)
    (h' : ∀ y J', Good t'.PP.L y J' → val v' (GermB.zz t').left y J' = 1)
    (v : LB.Gen (LB.LinComb t.PP.L (adφ t a) adε)) (hv : v.IsGen)
    (h : ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over B)).left) (z : Z) J, Good t.PP.L z J →
      val v (r ≫ (GermB.zz t).left) z J = 1)
    {Z : Scheme.{0}} (r : Z ⟶ (t'.G ⊗ t'.G).left) (z : Z) J J' (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J') :
    val v (r ≫ (sqMap mp).left) z J =
      (∏ k, gw w (r ≫ adφ t' a k) z (J ((r ≫ adφ t' a k) ≫ mp.φ)) (J' (r ≫ adφ t' a k)) ^ adε k) * val v' r z J' := by sorry
