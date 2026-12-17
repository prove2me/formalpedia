-- Prove2me | Theorems.hex_6f.hex_a6.Thm_MainStatements_Tam_A_up_core
-- name    : MainStatements.Tam.A.up_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T05:53:07.826154+00:00
-- url     : https://prove2.me/theorems/6fa6a568-3423-560c-ac3d-ff6256f7c30c
-- title:
--   A: up core
-- statement:
--   The A construction uses the up core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ExponentialThreeBound/LeExpThree.lean#L91-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/ExponentialThreeBound/LeExpThree.lean#L91-L179

import Definitions.hex_a6.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_LowSt
import Definitions.hex_00.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureTranslateLevelRealBoxLeIndexMulStatement
import Definitions.hex_e2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePartMemFullLevelOfKeepsSelfDualLatticeStatement
import Definitions.hex_4f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousRealComponentHomUnitaryAdelicStatement
import Definitions.hex_3d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIndexBoundOfPrintsStatement
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_9c.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_ExponentialThreeBound_LeExpThree
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open MeasureTheory Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.A
open GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes

theorem MainStatements.Tam.A.up_core (hV : VolSt) (hS : StabSt) (hN : NumSt) (D : D7) (Tu : Type) (C : LevCh D Tu) (t0 : Tu) (hC : C.Is t0)
    (i : Fin D.R.m) (P : LevelP C.Pg D.R.r ℂ) (μ : MeasureTheory.Measure (GA D (Wc D i))) (𝓕 : Set (GA D (Wc D i)))
    (hF : IsMeasFD (Wc D i) (levW C i P) μ 𝓕) (L : ℝ) (hL : Sizes D L) (hIB : IndexBound C i P) :
    Real.log (μ 𝓕).toReal ≤ D.R.f * (D.R.r : ℝ) ^ 2 * Real.log ((D.R.r : ℝ) + 3) + (38 + 81) * (D.R.f * (D.R.r : ℝ) ^ 2 * L) := by sorry
