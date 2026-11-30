-- Prove2me | Theorems.hex_4b.hex_2f.Thm_Formalism_FourierDecayAlt_P_PBM_fvec_low
-- name    : Formalism.FourierDecayAlt.P.PBM.fvec_low
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:11:38.283438+00:00
-- url     : https://prove2.me/theorems/4b2f9e06-ed1c-51b5-896c-bd8e8dc1e409
-- title:
--   PBM: fvec low
-- statement:
--   The PBM construction uses the fvec low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L326-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L326-L328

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
attribute [local instance] uniqueFinZeroSucc

theorem Formalism.FourierDecayAlt.P.PBM.fvec_low {r : ℕ} (z : Fin (2 * r + k + 1) → ℂ) (a : Fin (r + 1)) (ha : a.val < r) :
    fvec k r z a = bvec (eI k r ⟨a.val, ha⟩) := by sorry
