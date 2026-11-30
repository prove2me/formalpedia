-- Prove2me | Theorems.hex_95.hex_85.Thm_GlobalTheory_ChartVal_jeq_main
-- name    : GlobalTheory.ChartVal.jeq_main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:22:34.374054+00:00
-- url     : https://prove2.me/theorems/958532a2-bcba-4533-b09d-f508f6dae3eb
-- title:
--   Chart Val: jeq main
-- statement:
--   The Chart Val construction uses the jeq main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/HarmonicValuesEqOfRelatedBiextensions.lean#L93-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/HarmonicValuesEqOfRelatedBiextensions.lean#L93-L165

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermExpAddAndEvConst
import Definitions.hex_01.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesJetEqCalculusStatement
import Definitions.hex_a3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqFormalExpIffAndExistsLogStatement
import Definitions.hex_a9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ConstantCoeffInvariantPolyOperatorJetEqStatement
import Definitions.hex_91.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_InvariantPolyOperatorCopiesTransportedLawStatement
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalChartJetRelUnitOneOnAxesStatement
import Definitions.hex_cf.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonicalGaugeDifferenceBiadditiveJetStatement
import Definitions.hex_c8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJetStatement
import Definitions.hex_a8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsCanonicalGaugeSubBiadditiveStatement
import Definitions.hex_da.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValueCopiesGaugeIndependentStatement
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartVal
variable {k : Type} [CommRing k] {d : ℕ}

theorem GlobalTheory.ChartVal.jeq_main [Algebra ℚ k] {n : ℕ} (m q : ℕ) (φ φi a : Pt k 1 d) (hinv : IsInvPair φ φi) (ha : GP a)
    (h h' lam : PS k 2 d) (hh : MvPowerSeries.constantCoeff h = 0) (hh' : MvPowerSeries.constantCoeff h' = 0)
    (hl : MvPowerSeries.constantCoeff lam = 0)
    (hj : JEq m h' (ev ![comp1 φ (pt k (n := 2) d 0), comp1 φ (pt k (n := 2) d 1)] h + lam)) (f' : PS k n d) :
    JEq m (f' * FB.expS k ((q : k) • ∑ b : Fin n, ev (n := n) ![pt k d b]
        (ev (n := 1) ![pt k d 0, comp1 (comp1 φi (comp1 a φ)) (pt k d 0)] h')))
      (ev (n := n) (fun b => comp1 φ (pt k (n := n) d b))
        (ev (n := n) (fun b => comp1 φi (pt k (n := n) d b))
          (f' * ∏ b : Fin n, (ev ![pt k (n := n) d b, comp1 (comp1 φi (comp1 a φ)) (pt k (n := n) d b)]
            (FB.expS k lam)) ^ q) *
        FB.expS k ((q : k) • ∑ b : Fin n, ev (n := n) ![pt k d b]
          (ev (n := 1) ![pt k d 0, comp1 a (pt k d 0)] h)))) := by sorry
