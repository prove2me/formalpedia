-- Prove2me | Theorems.hex_8c.hex_3c.Thm_GlobalTheory_ConjDeriv_conjCoord_coordVec
-- name    : GlobalTheory.ConjDeriv.conjCoord_coordVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:32:39.505863+00:00
-- url     : https://prove2.me/theorems/8c3c743a-7ed0-5b40-b1a2-73403c5dfe8d
-- title:
--   Conj Deriv: conj Coord coord Vec
-- statement:
--   The Conj Deriv construction uses the conj Coord coord Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivative.lean#L19-L22

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.ConjDeriv
open GlobalTheory.ConjChart

theorem GlobalTheory.ConjDeriv.conjCoord_coordVec {d : ℕ} (b : Fin d) : conjCoord d (GlobalTheory.GoodMetric.coordVec b) = GlobalTheory.GoodMetric.coordVec b := by sorry
