-- Prove2me | Theorems.hex_89.hex_a7.Thm_GlobalTheory_Desc_SqLin_exists_diag
-- name    : GlobalTheory.Desc.SqLin.exists_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:05:55.232073+00:00
-- url     : https://prove2.me/theorems/89a772f8-d58e-5062-a712-5ff675a47fc6
-- title:
--   Sq Lin: exists diag
-- statement:
--   The Sq Lin construction uses the exists diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitEqPositiveSquaresTimesSelfAdjoint.lean#L103-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitEqPositiveSquaresTimesSelfAdjoint.lean#L103-L130

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_c1.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitEqPositiveSquaresTimesSelfAdjoint
import Theorems.hex_b4.hex_cc.Thm_GlobalTheory_PeriodNonempty_exists_diag
import Theorems.hex_63.hex_45.Thm_GlobalTheory_SS_ArcInf_TwoVarSetup_exists_diag
import Theorems.hex_d9.hex_76.Thm_GlobalTheory_TriangularIsometryBoundedPowers_exists_diag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.SqLin
open scoped MatrixOrder

theorem GlobalTheory.Desc.SqLin.exists_diag {n : ℕ} (T B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef)
    (hT : (B * T).PosDef) :
    ∃ (P Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), P * Q = 1 ∧ Q * P = 1 ∧ (∀ i, 0 < d i) ∧
      T = P * diagonal d * Q := by sorry
