-- Prove2me | Theorems.hex_82.hex_31.Thm_GlobalTheory_SupMeas_isDS_continuousOn
-- name    : GlobalTheory.SupMeas.isDS_continuousOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:02:10.858944+00:00
-- url     : https://prove2.me/theorems/82314acf-0cdb-58e1-9579-5deb90d17db1
-- title:
--   Sup Meas: is DS continuous On
-- statement:
--   The Sup Meas construction uses the is DS continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsCoefContinuousOn.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IsCoefContinuousOn.lean#L13-L24

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_41.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCellStatement
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_11.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsCoefContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SupMeas

theorem GlobalTheory.SupMeas.isDS_continuousOn {k r : ℕ} {R : Rep k r} {ε : Fin (2 * r + k + 1) → Bool} {μ : Fin (2 * r + k + 1) → ℝ}
    (h : R.IsDS ε μ) (v : R.H) : ContinuousOn (fun g => R.σ g v) (GG k r) := by sorry
