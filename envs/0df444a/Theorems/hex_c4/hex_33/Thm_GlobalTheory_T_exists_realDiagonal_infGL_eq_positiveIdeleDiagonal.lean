-- Prove2me | Theorems.hex_c4.hex_33.Thm_GlobalTheory_T_exists_realDiagonal_infGL_eq_positiveIdeleDiagonal
-- name    : GlobalTheory.T.exists_realDiagonal_infGL_eq_positiveIdeleDiagonal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T02:44:47.757076+00:00
-- url     : https://prove2.me/theorems/c433f480-106b-55cb-92a8-343e322248e0
-- title:
--   T: exists real Diagonal inf GL eq positive Idele Diagonal
-- statement:
--   The T construction uses the exists real Diagonal inf GL eq positive Idele Diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealDiagonalInfGLEqPositiveIdeleDiagonalStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealDiagonalInfGLEqPositiveIdeleDiagonalStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealDiagonalInfGLEqPositiveIdeleDiagonal
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealDiagonalInfGLEqPositiveIdeleDiagonalStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_realDiagonal_infGL_eq_positiveIdeleDiagonal : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), ∃ d : GL (Fin a) (Cinf E), d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) ∧ diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) = infGL E a d := by sorry
