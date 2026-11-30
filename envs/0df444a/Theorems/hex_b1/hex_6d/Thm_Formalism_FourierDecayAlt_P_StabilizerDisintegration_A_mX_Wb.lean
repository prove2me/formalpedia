-- Prove2me | Theorems.hex_b1.hex_6d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_mX_Wb
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.mX_Wb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:41:17.436138+00:00
-- url     : https://prove2.me/theorems/b16d9d93-7931-4250-aee2-9652b970c6aa
-- title:
--   A: m X Wb
-- statement:
--   The A construction uses the m X Wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MatExtMulVec.lean#L129-L140

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.mX_Wb (vX : Matrix (Fin r) (Fin r) ℂ) {w : Fin (2 * r + k + 1) → ℂ} (hw : inWb k r w) :
    C2.mX k r vX *ᵥ w = w := by sorry
