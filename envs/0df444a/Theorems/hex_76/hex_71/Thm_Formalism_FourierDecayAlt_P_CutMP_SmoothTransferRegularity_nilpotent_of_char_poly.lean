-- Prove2me | Theorems.hex_76.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_nilpotent_of_char_poly
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nilpotent_of_char_poly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:56:42.360848+00:00
-- url     : https://prove2.me/theorems/76714239-8883-5e22-b2f5-76014c125cba
-- title:
--   Smooth Transfer Regularity: nilpotent of char poly
-- statement:
--   The Smooth Transfer Regularity construction uses the nilpotent of char poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentOfCharPoly.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentOfCharPoly.lean#L12-L32

import Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
import Definitions.hex_63.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentOfCharPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix Polynomial
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nilpotent_of_char_poly : NilOfCharpoly := by sorry
