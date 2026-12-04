-- Prove2me | Theorems.hex_70.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_cay_eq_MC
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cay_eq_MC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:58.055401+00:00
-- url     : https://prove2.me/theorems/707e4380-cac5-56db-bd4e-bcf8d0823f79
-- title:
--   Smooth Transfer Regularity: cay eq MC
-- statement:
--   The Smooth Transfer Regularity construction uses the cay eq MC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleySmoothnessHolds.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleySmoothnessHolds.lean#L31-L35

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_47.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleySmoothnessHolds
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cay_eq_MC {k r : ℕ} (g₀ : B.Mat k r) :
    (fun X : B.Mat k r => g₀ * cay X) = fun X => (toMC _).symm (cayMC (toMC _ g₀) (toMC _ X)) := by sorry
