-- Prove2me | Theorems.hex_b0.hex_f7.Thm_Formalism_FourierDecayAlt_P_PBM_herm_lift
-- name    : Formalism.FourierDecayAlt.P.PBM.herm_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:49:59.223124+00:00
-- url     : https://prove2.me/theorems/b0f79f5c-1fed-5d2d-ab67-f4f3d3b32c0b
-- title:
--   PBM: herm lift
-- statement:
--   The PBM construction uses the herm lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L136-L141

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_72.hex_14.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_lift
import Theorems.hex_74.hex_6d.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_lift
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_c4.hex_d2.Thm_PI_QnLevBasicsW_herm_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.herm_lift (u u' : Fin (2 * 0 + k + 1) → ℂ) :
    herm (Hpk k (j + 0)) (liftVec k j 0 u) (liftVec k j 0 u') = herm (Hpk k 0) u u' := by sorry
