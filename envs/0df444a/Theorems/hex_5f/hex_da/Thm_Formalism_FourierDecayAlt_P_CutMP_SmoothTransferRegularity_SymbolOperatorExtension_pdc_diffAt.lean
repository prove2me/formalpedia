-- Prove2me | Theorems.hex_5f.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_SymbolOperatorExtension_pdc_diffAt
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.SymbolOperatorExtension.pdc_diffAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:43.013761+00:00
-- url     : https://prove2.me/theorems/5fdac704-0cd5-5931-9bde-db0240bbe33e
-- title:
--   Symbol Operator Extension: pdc diff At
-- statement:
--   The Symbol Operator Extension construction uses the pdc diff At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymbolOperatorFieldHolds.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymbolOperatorFieldHolds.lean#L57-L60

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_32.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorFieldHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.SymbolOperatorExtension
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.SymbolOperatorExtension.pdc_diffAt {O : Set (Fin d → ℝ)} (hO : IsOpen O) {u : (Fin d → ℝ) → ℂ} {m : ℕ}
    (hu : ContDiffOn ℝ (m : WithTop ℕ∞) u O) (l : List (Fin d)) (hl : l.length + 1 ≤ m) {x : Fin d → ℝ}
    (hx : x ∈ O) : DifferentiableAt ℝ (pdc l u) x := by sorry
