-- Prove2me | Theorems.hex_d7.hex_8f.Thm_GlobalTheory_CompanionTheory_GelfRec_natDegree_entrySum_le
-- name    : GlobalTheory.CompanionTheory.GelfRec.natDegree_entrySum_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:57.604516+00:00
-- url     : https://prove2.me/theorems/d78fc72a-3908-553d-9b15-a28e05f322fb
-- title:
--   Gelf Rec: nat Degree entry Sum le
-- statement:
--   The Gelf Rec construction uses the nat Degree entry Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceElementGelfandPolynomialFormula.lean#L92-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceElementGelfandPolynomialFormula.lean#L92-L100

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_94.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetAddOnesField
import Definitions.hex_ea.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementGelfandPolynomialFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelfRec
open Polynomial Matrix

theorem GlobalTheory.CompanionTheory.GelfRec.natDegree_entrySum_le (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (c : ℂ) (k : ℕ) :
    (entrySum (adjugate ((X - C c : ℂ[X]) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ[X]) + A.map C))
      A k).natDegree ≤ m := by sorry
