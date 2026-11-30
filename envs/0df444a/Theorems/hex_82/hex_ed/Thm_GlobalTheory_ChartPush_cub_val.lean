-- Prove2me | Theorems.hex_82.hex_ed.Thm_GlobalTheory_ChartPush_cub_val
-- name    : GlobalTheory.ChartPush.cub_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:52:36.412717+00:00
-- url     : https://prove2.me/theorems/82ed2d9f-b876-4ed8-a9b1-00c27ef81163
-- title:
--   Chart Push: cub val
-- statement:
--   The Chart Push construction uses the cub val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L107-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/HarmonicValuesInvariantUniversalEndomorphism.lean#L107-L134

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

theorem GlobalTheory.ChartPush.cub_val (hc : LB.Gen.Maps (LB.linCombIso w (thφ t'.G (x3 t'.G)) thε) t'.cub.t (ν.cm.thetaPull t.PP.L t.cub.t))
    {Y : Scheme.{0}} {g : Y ⟶ X} {g' : Y ⟶ X'} {a' b' c' : Over.mk g' ⟶ t'.G} {a b c : Over.mk g ⟶ t.G}
    (ha : a'.left ≫ ν.φ = a.left) (hb : b'.left ≫ ν.φ = b.left) (hc' : c'.left ≫ ν.φ = c.left) (r : Z ⟶ Y) :
    val (L := t.PP.L) (φ := thφ t.G (x3 t.G)) (ε := thε) t.cub.t (r ≫ (lift a (lift b c)).left) z J =
      lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) (a' * b') c' *
        (lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) a' c')⁻¹ *
        (lam (fun p : Over.mk g' ⟶ t'.G => om w z J J' (r ≫ p.left)) b' c')⁻¹ *
        val (L := t'.PP.L) (φ := thφ t'.G (x3 t'.G)) (ε := thε) t'.cub.t (r ≫ (lift a' (lift b' c')).left) z J' := by sorry
