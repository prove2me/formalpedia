-- Prove2me | Theorems.hex_bf.hex_98.Thm_GlobalTheory_GermValuationJetHarmonics_exists_chart_baseChange
-- name    : GlobalTheory.GermValuationJetHarmonics.exists_chart_baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:48:45.740184+00:00
-- url     : https://prove2.me/theorems/bf98af19-a777-5a90-964f-f1b2aeac8954
-- title:
--   Germ Valuation Jet Harmonics: exists chart base Change
-- statement:
--   The Germ Valuation Jet Harmonics construction uses the exists chart base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicValueConnectionIntegralChart.lean#L200-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HarmonicValueConnectionIntegralChart.lean#L200-L236

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_76.hex_53.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RawChartFormalBiextensionBaseChange
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_ab.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueCopiesGaugeIndependent
import Definitions.hex_84.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumSupportRename
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueGermsIndependentOfChart
import Definitions.hex_2f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueConnectionIntegralChart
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.GermValuationJetHarmonics
open GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]

theorem GlobalTheory.GermValuationJetHarmonics.exists_chart_baseChange {S S' : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] [CommRing S'] [Algebra c.F S']
    [Algebra ℚ S'] (φ : S →ₐ[c.F] S') {y : FrPt Xo c S} {y' : FrPt Xo c S'} (h : FrMap φ y y') (C : ChartAt Xo c y) :
    ∃ (x' : ∀ m, jO y' C.d m 1 ⟶ Xo.univ.t.G) (e' : ∀ m, FrTy y' C.d x' m),
      IsChart y' C.d (FBMap.mapFB φ.toRingHom C.B).G.F (FBMap.mapFB φ.toRingHom C.B).A.act
        (fun ℓ j => φ.toRingHom (C.uvec ℓ j)) x' ∧
      IsFrame y' C.d x' (FBMap.mapFB φ.toRingHom C.B).G.F (FBMap.mapFB φ.toRingHom C.B).A.act
        (FBMap.mapFB φ.toRingHom C.B).ph1 (FBMap.mapFB φ.toRingHom C.B).ph2 (FBMap.mapFB φ.toRingHom C.B).sy
        (FBMap.mapFB φ.toRingHom C.B).ad e' ∧
      LB.Gen.Corr Xo.univ.t.PP.L _ _ _ _
        (LB.pullGen Xo.univ.t.PP.L _ _ (eL y' C.d x' (FBMap.mapFB φ.toRingHom C.B).A.act e' C.wP 0)
          (homAt y'.x (jetAug : Jet S' (Fin 1 × Fin C.d) 0 →ₐ[S'] S')).left)
        (rigT Xo.univ.t.G Xo.univ.t.PP.L Xo.univ.t.PP.rig (overAt y'.x S') 1) ∧
      (∀ m, (x' m).left = spMap (jetCoef φ.toRingHom _ m) ≫ (C.x m).left) ∧
      ∀ (m : ℕ) (z : Sp (Jet S' (Fin 1 × Fin C.d) m)) (J), Good Xo.univ.t.PP.L z J →
        val (eL y' C.d x' (FBMap.mapFB φ.toRingHom C.B).A.act e' C.wP m) (𝟙 _) z J =
          val (eL y C.d C.x C.B.A.act C.e C.wP m) (spMap (jetCoef φ.toRingHom _ m)) z J := by sorry
