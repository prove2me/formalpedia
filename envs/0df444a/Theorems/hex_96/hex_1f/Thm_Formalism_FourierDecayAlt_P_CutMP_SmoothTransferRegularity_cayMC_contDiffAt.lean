-- Prove2me | Theorems.hex_96.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_cayMC_contDiffAt
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cayMC_contDiffAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:02:04.245512+00:00
-- url     : https://prove2.me/theorems/961fa61f-5bf9-57d8-82b2-8e849a2e2b54
-- title:
--   Smooth Transfer Regularity: cay MC cont Diff At
-- statement:
--   The Smooth Transfer Regularity construction uses the cay MC cont Diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleySmoothnessHolds.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleySmoothnessHolds.lean#L43-L49

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_47.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleySmoothnessHolds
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.cayMC_contDiffAt {m : ℕ} (g₀ X : MC m) (hX : IsUnit (1 - X)) : ContDiffAt ℝ ∞ (cayMC g₀) X := by sorry
