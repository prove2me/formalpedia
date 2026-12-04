-- Prove2me | Theorems.hex_c0.hex_ac.Thm_GlobalTheory_JSW_PieriDeterminant_det_zero
-- name    : GlobalTheory.JSW.PieriDeterminant.det_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:27.010619+00:00
-- url     : https://prove2.me/theorems/c0ac96e9-ffbb-553d-9d9a-c5995b1e96b6
-- title:
--   Pieri Determinant: det zero
-- statement:
--   The Pieri Determinant construction uses the det zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudi.lean#L38-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EsymmMulSchurPolynomialJacobiTrudi.lean#L38-L58

import Mathlib
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_67.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmEqSumFilterPermStatement
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDetStatement
import Definitions.hex_b9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMulSchurPolynomialJacobiTrudi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.PieriDeterminant

theorem GlobalTheory.JSW.PieriDeterminant.det_zero {n : ℕ} (l : Fin n → ℕ) (hl : Antitone l) (J : Finset (Fin n))
    (hJ : ¬ Antitone (l + (fun i => if i ∈ J then 1 else 0))) :
    Matrix.det (Matrix.of fun i k : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^
      ((l k + n - 1 - (k : ℕ)) + if k ∈ J then 1 else 0)) = 0 := by sorry
