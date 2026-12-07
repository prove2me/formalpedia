-- Prove2me | Theorems.hex_66.hex_9e.Thm_GlobalTheory_PrimeData_data_of_real
-- name    : GlobalTheory.PrimeData.data_of_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:10.831198+00:00
-- url     : https://prove2.me/theorems/669ed31e-184a-53e1-8c2c-7c839cd9afa4
-- title:
--   Prime Data: data of real
-- statement:
--   The Prime Data construction uses the data of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FiniteDimensionalOfModel.lean#L68-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/FiniteDimensionalOfModel.lean#L68-L82

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_27.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPoints
import Definitions.hex_56.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatementStatement
import Definitions.hex_7f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionAlt
import Definitions.hex_78.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionRatiosIntegral
import Definitions.hex_47.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RealPtNZOfCurveHyp
import Definitions.hex_f2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FiniteDimensionalOfModel
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PrimeData
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E} {ka wL wF : WeightFamilies.Wt D j}

theorem GlobalTheory.PrimeData.data_of_real (G : GlobalFamilyData (xplus X E hM) ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B)
    (g0 : B.Cusp j wF) (hC : Nonempty (CurveModel G la g0)) (hspan : SpanW (xplus X E hM) G.w S)
    (hmin : GenericSectionMinimumIntegral G la) (h1 : ESecSt G la) (h2 : Formalism.L2.Pj.LocStructSt G la)
    (hR : ∀ ζ : PtsG G la, ∃ (y : E.Pt' la) (hw : FromW ζ y),
      hw.ev (emb (xplus X E hM) la G.N (X.inc wF g0)) ≠ 0 ∧
      (j < D.R.m → hw.ev (emb (xplus X E hM) la G.N (X.inc _ G.et)) ≠ 0))
    (Gc Prw : ℝ) (Tn : ℕ) :
    ∃ Q : LocalPointData G la, Q.InCurve ∧ Q.InTie S ∧ Q.InLiftC S Gc Prw Tn := by sorry
