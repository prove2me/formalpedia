-- Prove2me | Theorems.hex_b7.hex_83.Thm_Formalism_FourierDecayAlt_P_PBM_liftVec_eB
-- name    : Formalism.FourierDecayAlt.P.PBM.liftVec_eB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:49:22.780052+00:00
-- url     : https://prove2.me/theorems/b7837dc8-170f-5c62-8698-443b6c3d9ba6
-- title:
--   PBM: lift Vec e B
-- statement:
--   The PBM construction uses the lift Vec e B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L69-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L69-L85

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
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

theorem Formalism.FourierDecayAlt.P.PBM.liftVec_eB (u : Fin (2 * 0 + k + 1) → ℂ) (x : Ix k j 0) :
    liftVec k j 0 u (eB k j 0 x) = Sum.elim (Sum.elim (fun _ => 0) u) (fun _ => 0) x := by sorry
