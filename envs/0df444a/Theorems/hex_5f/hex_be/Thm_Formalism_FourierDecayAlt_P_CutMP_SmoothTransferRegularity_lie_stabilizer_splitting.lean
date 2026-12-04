-- Prove2me | Theorems.hex_5f.hex_be.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_lie_stabilizer_splitting
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.lie_stabilizer_splitting
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:24:42.223694+00:00
-- url     : https://prove2.me/theorems/5fbe5c1d-6f2d-5399-be78-ed5bc4906384
-- title:
--   Smooth Transfer Regularity: lie stabilizer splitting
-- statement:
--   The Smooth Transfer Regularity construction uses the lie stabilizer splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L220-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StabilizerFixesTailCoords.lean#L220-L298

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open LieSplitPf

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.lie_stabilizer_splitting : LieSsetSplit := by sorry
