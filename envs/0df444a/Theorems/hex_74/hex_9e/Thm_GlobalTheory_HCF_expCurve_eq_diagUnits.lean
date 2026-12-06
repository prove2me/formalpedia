-- Prove2me | Theorems.hex_74.hex_9e.Thm_GlobalTheory_HCF_expCurve_eq_diagUnits
-- name    : GlobalTheory.HCF.expCurve_eq_diagUnits
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T17:48:32.927967+00:00
-- url     : https://prove2.me/theorems/749e4dcb-778f-5e51-b418-d14ac4350f04
-- title:
--   HCF: exp Curve eq diag Units
-- statement:
--   The HCF construction uses the exp Curve eq diag Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAbsDetMulArchimedeanExpScalarCurve.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAbsDetMulArchimedeanExpScalarCurve.lean#L11-L21

import Mathlib
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_f2.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAbsDetMulArchimedeanExpScalarCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory GlobalTheory.HCF

theorem GlobalTheory.HCF.expCurve_eq_diagUnits (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (t : ℝ) :
    expCurve E a t = GroundTheory.Automorphic.Reduction.diagUnits a
      (fun _ : Fin a => GroundTheory.Automorphic.Reduction.posIdele (K := E) (Real.exp t) (Real.exp_pos t)) := by sorry
