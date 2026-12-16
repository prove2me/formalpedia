-- Prove2me | Theorems.hex_ca.hex_63.Thm_GlobalTheory_Mem_Col2_QChi_NearLev_chiFin_triv
-- name    : GlobalTheory.Mem.Col2.QChi.NearLev.chiFin_triv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:56:10.386534+00:00
-- url     : https://prove2.me/theorems/ca6330b0-79e9-566a-9b6c-695cd7e64ba1
-- title:
--   Near Lev: chi Fin triv
-- statement:
--   The Near Lev construction uses the chi Fin triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PenultimateChartLocalGroupMemNearLevelSet.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PenultimateChartLocalGroupMemNearLevelSet.lean#L26-L30

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValLtOfRedM
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NearPair
import Definitions.hex_89.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElementSameCharacterNearBad
import Definitions.hex_04.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelElementAtBadPrimesIntegralAndNearStatement
import Definitions.hex_57.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrameStatement
import Definitions.hex_cb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdPointMatrixAndInverseIntegralAtEveryPrimeStatement
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMiddleStepLevelInverseLiftsStatement
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsFramesCongrAwayFromBadPrimes
import Definitions.hex_e6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PenultimateChartLocalGroupMemNearLevelSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.QChi GlobalTheory.Mem.Col2.QChi.NearLev

theorem GlobalTheory.Mem.Col2.QChi.NearLev.chiFin_triv {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) {T i : ℕ} {hi : i ≤ B.R.m}
    {bad : Set (HeightOneSpectrum (𝓞 B.host.F))}
    (S : StepLevel (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (gramN (I.rec7 l Z) i hi) T (I.rec7 l Z).R.f bad) :
    ChiFin I l Z (triv S) := by sorry
