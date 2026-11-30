-- Prove2me | Theorems.hex_92.hex_a5.Thm_GlobalTheory_ChartPush_ad_val
-- name    : GlobalTheory.ChartPush.ad_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:51:34.885392+00:00
-- url     : https://prove2.me/theorems/92a5dc71-9a09-47b3-831c-fdcfee2b57d8
-- title:
--   Chart Push: ad val
-- statement:
--   The Chart Push construction uses the ad val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L176-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L176-L250

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
variable {Z : Scheme.{0}} {z : Z} {J : (Z ⟶ t.G.left) → t.PP.L.ι} {J' : (Z ⟶ t'.G.left) → t'.PP.L.ι}
  (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J')
include hJ hJ'

theorem GlobalTheory.ChartPush.ad_val (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen) {c : 𝓞 E} {wL : AdT t c} {wL' : AdT t' c}
    (hL : wL.IsGen) (hL' : wL'.IsGen)
    (hn : ∀ (r : Z ⟶ (𝟙_ (Over X)).left), val wL (r ≫ (GermB.zz t).left) z J = 1)
    {Y : Scheme.{0}} {g : Y ⟶ X} {g' : Y ⟶ X'} {a' b' : Over.mk g' ⟶ t'.G} {a b : Over.mk g ⟶ t.G}
    (ha : a'.left ≫ ν.φ = a.left) (hb : b'.left ≫ ν.φ = b.left) (r : Z ⟶ Y)
    (hn' : val wL' (r ≫ (lift (1 : Over.mk g' ⟶ t'.G) (1 : Over.mk g' ⟶ t'.G)).left) z J' = 1) :
    val wL (r ≫ (lift a b).left) z J =
      lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) a' (b' ≫ t'.act.act (H.bar c)) *
      (lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) (a' ≫ t'.act.act c) b')⁻¹ *
      val wL' (r ≫ (lift a' b').left) z J' := by sorry
