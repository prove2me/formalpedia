-- Prove2me | Theorems.hex_be.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_operator_left_capelli
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.operator_left_capelli
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:24:41.735925+00:00
-- url     : https://prove2.me/theorems/be9c2ba0-cd4b-5d19-a5d0-a53b8465af73
-- title:
--   Smooth Transfer Regularity: operator left capelli
-- statement:
--   The Smooth Transfer Regularity construction uses the operator left capelli property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordFamilySymbolHolds.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordFamilySymbolHolds.lean#L61-L61

import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
import Definitions.hex_52.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordFamilySymbolHolds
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.operator_left_capelli : OpCapLOf := by sorry
