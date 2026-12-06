-- Prove2me | Theorems.hex_d3.hex_2a.Thm_GlobalTheory_StdCover_exists_value
-- name    : GlobalTheory.StdCover.exists_value
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:19:49.255353+00:00
-- url     : https://prove2.me/theorems/d32af41b-2468-5d41-b530-490e8d27cf57
-- title:
--   Std Cover: exists value
-- statement:
--   The Std Cover construction uses the exists value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/StandardCoverShortValueEqThetaValue.lean#L278-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/StandardCoverShortValueEqThetaValue.lean#L278-L317

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ModuliUnivEtaKilled
import Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueNaturalAlgebraMap
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Definitions.hex_dc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AdmissibleColumnsLeAndHarmonicMapCover
import Definitions.hex_39.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlphaFormHarmonicValueAtFramedPoint
import Definitions.hex_c1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueNormalisedPullbackRationalNorm
import Definitions.hex_3e.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsNormalisedPullbackSectionMul
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsUniqueSymmetricTranslateOddLevel
import Definitions.hex_34.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NormalisedPullbackCommutesSymmetricTranslations
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_ee.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueEqChartValue
import Definitions.hex_8d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueChainRuleNormalizedPullback
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_50.hex_da.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortThetaValueFieldEqMapSubfieldData
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_9f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StandardCoverShortValueEqThetaValue
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_b5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_exists_value
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_1c.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_value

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
open GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.StdCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Xo₂ : Moduli Dw l₂} {c₂ : Coeff l₂}

theorem GlobalTheory.StdCover.exists_value [StarRing (𝓞 E)] {nab : NabV Xo c} {n : ℕ} {d : DeltaDat Xo c n} (hd : d.IsLev)
    (hn : IsNab Xo c nab) (hn₂ : IsNab d.Xo₂ d.c₂ d.nab₂) {m N : ℕ} {a : (E →+* ℂ) × ℕ → ℕ} {x q : Fin m → Dw.La}
    {P : MvPolynomial (LtN Dw m) c.F} (hN : Odd N) (hMN : l.M ∣ N) (hP : P ∈ harmA c a m)
    (hq : ∀ b, q b ∈ (d.I • ⊤ : Submodule (𝓞 E) Dw.La) ∧
      q b - (d.pd : 𝓞 E) • x b ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La))
    {k : Type} [Field k] [Algebra c.F k] [Algebra d.c₂.F k]
    (hk : ∀ t : c.F, algebraMap d.c₂.F k (d.eF t) = algebraMap c.F k t) {y : FrPt Xo c k} {y₂ : FrPt d.Xo₂ d.c₂ k}
    (hy : FrOver d y₂ y) {t : Fin m → (ptO d.Xo₂ y₂.x ⟶ d.Xo₂.univ.t.G)}
    (ht : ∀ b, t b ^ N = levPt d.Xo₂ y₂.x (q b) ∧ ∃ j : ℕ, KilledBy d.Xo₂ (d.l₂.Mb ^ j) (t b)) :
    ∃ v, ThValAt Xo c nab y x P v ∧ ∀ (z : Fin m → (ptO d.Xo₂ y₂.x ⟶ d.Xo₂.univ.t.G))
      (F : Fin m → LB.Sec (LPow d.Xo₂.univ.t.G d.Xo₂.univ.t.PP.L ((N : ℤ) ^ 2) (ptO d.Xo₂ y₂.x))),
      (∀ b, z b ^ N = 1) → (∀ b, IsUUOver d.Xo₂.univ.t.G d.Xo₂.univ.t.PP N y₂.s (z b) (t b) (F b)) →
      ∑ e ∈ (MvPolynomial.map (d.eF : c.F →+* d.c₂.F) P).support,
        algebraMap d.c₂.F k ((MvPolynomial.map (d.eF : c.F →+* d.c₂.F) P).coeff e) *
          ∏ b, d.nab₂ y₂ ((N : ℤ) ^ 2) (F b) (colOf e b) =
        (N : k) ^ (MvPolynomial.map (d.eF : c.F →+* d.c₂.F) P).totalDegree * v := by sorry
