-- Prove2me | Theorems.hex_8a.hex_ce.Thm_GlobalTheory_T_adelicAbsDet_mul_archimedeanExpScalarCurve
-- name    : GlobalTheory.T.adelicAbsDet_mul_archimedeanExpScalarCurve
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:04:31.584016+00:00
-- url     : https://prove2.me/theorems/8ace385d-4386-544f-9359-cff343c69fee
-- title:
--   T: adelic Abs Det mul archimedean Exp Scalar Curve
-- statement:
--   The T construction uses the adelic Abs Det mul archimedean Exp Scalar Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAbsDetMulArchimedeanExpScalarCurveStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAbsDetMulArchimedeanExpScalarCurveStatement.lean#L6-L8

import Mathlib
import Definitions.hex_f2.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAbsDetMulArchimedeanExpScalarCurve
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAbsDetMulArchimedeanExpScalarCurveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicAbsDet_mul_archimedeanExpScalarCurve : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (g : GA E a) (t : ℝ),
    absDetA (g * expCurve E a t) = absDetA g * Real.exp (t * (a * Module.finrank ℚ E)) := by sorry
