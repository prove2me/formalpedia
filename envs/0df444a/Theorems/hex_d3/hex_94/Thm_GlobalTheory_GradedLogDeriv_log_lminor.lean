-- Prove2me | Theorems.hex_d3.hex_94.Thm_GlobalTheory_GradedLogDeriv_log_lminor
-- name    : GlobalTheory.GradedLogDeriv.log_lminor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:24:13.885954+00:00
-- url     : https://prove2.me/theorems/d394125d-707f-5471-bd62-868cc489bfce
-- title:
--   Graded Log Deriv: log lminor
-- statement:
--   The Graded Log Deriv construction uses the log lminor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMetricDerivativeBound.lean#L47-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMetricDerivativeBound.lean#L47-L84

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugateStatement
import Definitions.hex_56.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecompositionStatement
import Definitions.hex_05.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBoundStatement
import Definitions.hex_e8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBoundStatement
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBoundStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMetricDerivativeBound
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedLogDeriv

theorem GlobalTheory.GradedLogDeriv.log_lminor {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (H : E → Matrix (Fin m) (Fin m) ℂ)
    (w : E) (hH : ∀ᶠ w' in 𝓝 w, (H w').IsHermitian) (hp : (H w).PosDef)
    (hd : ∀ a b, DifferentiableAt ℝ (fun w' => H w' a b) w) (k : Fin (m + 1)) :
    DifferentiableAt ℝ (fun w' => Real.log (lminor (H w') k).re) w ∧ ∀ ξ : E,
      fderiv ℝ (fun w' => Real.log (lminor (H w') k).re) w ξ =
        2 * (((H w).submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt)))⁻¹ *
          (wirt H w ξ).submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt))
            (Fin.castLE (Nat.le_of_lt_succ k.isLt))).trace.re := by sorry
