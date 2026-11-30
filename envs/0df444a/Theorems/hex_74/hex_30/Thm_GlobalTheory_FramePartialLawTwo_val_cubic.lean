-- Prove2me | Theorems.hex_74.hex_30.Thm_GlobalTheory_FramePartialLawTwo_val_cubic
-- name    : GlobalTheory.FramePartialLawTwo.val_cubic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:40:12.295405+00:00
-- url     : https://prove2.me/theorems/74302d41-9e5e-5346-af95-cf7783e06ed6
-- title:
--   Frame Partial Law Two: val cubic
-- statement:
--   The Frame Partial Law Two construction uses the val cubic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameSecondPartialLawIffPullback.lean#L126-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameSecondPartialLawIffPullback.lean#L126-L150

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FramePartialLawTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {t' : SAB H (Sp S)} {mp : SABMap t' t x0}
  {w : LB.Iso t'.PP.L (t.PP.L.pull mp.φ)}

theorem GlobalTheory.FramePartialLawTwo.val_cubic (hθ : LB.Gen.Maps (LB.linCombIso w (thφ t'.G (x3 t'.G)) thε) t'.cub.t
      (mp.cm.thetaPull t.PP.L t.cub.t)) {Y : Scheme.{0}} {s : Y ⟶ X0} {s' : Y ⟶ Sp S}
    (a b c : Over.mk s ⟶ t.G) (a' b' c' : Over.mk s' ⟶ t'.G) (ha : a'.left ≫ mp.φ = a.left)
    (hb : b'.left ≫ mp.φ = b.left) (hc : c'.left ≫ mp.φ = c.left) {y : Y} {J J'}
    (hJ : Good t.PP.L y J) (hJ' : Good t'.PP.L y J') :
    val (LB.pullGen t.PP.L (thφ t.G (x3 t.G)) thε t.cub.t (lift a (lift b c)).left) (𝟙 Y) y J =
      (om w y J J' (a' * b' * c').left * (om w y J J' (a' * b').left)⁻¹ * (om w y J J' (a' * c').left)⁻¹ *
        (om w y J J' (b' * c').left)⁻¹ * om w y J J' a'.left * om w y J J' b'.left * om w y J J' c'.left *
        (om w y J J' (1 : Over.mk s' ⟶ t'.G).left)⁻¹) *
      val (LB.pullGen t'.PP.L (thφ t'.G (x3 t'.G)) thε t'.cub.t (lift a' (lift b' c')).left) (𝟙 Y) y J' := by sorry
