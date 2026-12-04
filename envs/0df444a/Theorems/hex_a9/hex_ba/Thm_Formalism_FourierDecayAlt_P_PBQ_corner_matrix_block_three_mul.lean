-- Prove2me | Theorems.hex_a9.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBQ_corner_matrix_block_three_mul
-- name    : Formalism.FourierDecayAlt.P.PBQ.corner_matrix_block_three_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:46:45.845154+00:00
-- url     : https://prove2.me/theorems/a9baf92a-234b-5a6a-84b6-2d015f360cff
-- title:
--   PBQ: corner matrix block three mul
-- statement:
--   The PBQ construction uses the corner matrix block three mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerMatrixBlockThreeMul.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerMatrixBlockThreeMul.lean#L37-L43

import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_a2.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerMatrixBlockThreeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBQ.corner_matrix_block_three_mul (A11 : Matrix (Fin p) (Fin p) ℂ) (A12 : Matrix (Fin p) (Fin (2 * ρ + k + 1)) ℂ)
    (A13 : Matrix (Fin p) (Fin p) ℂ) (A21 : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ) (A22 : B.Mat k ρ)
    (A23 : Matrix (Fin (2 * ρ + k + 1)) (Fin p) ℂ) (g : B.Mat k (p + ρ)) :
    U.Zh k p ρ (U.blk3 A11 A12 A13 A21 A22 A23 0 0 1 * g) = U.Zh k p ρ g := by sorry
