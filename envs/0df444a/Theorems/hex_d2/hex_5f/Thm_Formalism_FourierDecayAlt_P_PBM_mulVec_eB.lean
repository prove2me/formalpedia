-- Prove2me | Theorems.hex_d2.hex_5f.Thm_Formalism_FourierDecayAlt_P_PBM_mulVec_eB
-- name    : Formalism.FourierDecayAlt.P.PBM.mulVec_eB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:49:27.613157+00:00
-- url     : https://prove2.me/theorems/d25fbb38-7846-5a5e-8f17-84dc491318e6
-- title:
--   PBM: mul Vec e B
-- statement:
--   The PBM construction uses the mul Vec e B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L87-L89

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

theorem Formalism.FourierDecayAlt.P.PBM.mulVec_eB {ρ : ℕ} (M : B.Mat k (j + ρ)) (v : Fin (2 * (j + ρ) + k + 1) → ℂ) (x : Ix k j ρ) :
    (M *ᵥ v) (eB k j ρ x) = ∑ y, M (eB k j ρ x) (eB k j ρ y) * v (eB k j ρ y) := by sorry
