-- Prove2me | Theorems.hex_8d.hex_1f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_smul_mulVec___90f8cf0edc23
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_smul_mulVec___90f8cf0edc23
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:57:35.427484+00:00
-- url     : https://prove2.me/theorems/8d1f66ae-db72-5aa2-be7f-bd4efd039e50
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf smul mul Vec   90f8cf0edc23: P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf smul mul
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf smul mul Vec   90f8cf0edc23 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Smooth Transfer Regularity Cmp Zero Pf smul mul Vec   90f8cf0edc23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L193-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CompactZeroHolds.lean#L193-L196

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_smul_mulVec___90f8cf0edc23 (c : ℂ) (M : B.Mat k r) (v : Fin (2 * r + k + 1) → ℂ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«SmoothTransferRegularity».«CmpZeroPf».«smul_mulVec''» := P2M_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_smul_mulVec___90f8cf0edc23
