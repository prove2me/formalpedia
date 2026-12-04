-- Prove2me | Theorems.hex_c6.hex_c4.Thm_Formalism_FourierDecayAlt_P_CutSE_rd_pow_le
-- name    : Formalism.FourierDecayAlt.P.CutSE.rd_pow_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:54.978204+00:00
-- url     : https://prove2.me/theorems/c6c432b6-e757-5c62-a205-7227e38645d4
-- title:
--   Cut SE: rd pow le
-- statement:
--   The Cut SE construction uses the rd pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDAsm.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDAsm.lean#L40-L46

import Definitions.hex_63.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE_RDWave
import Definitions.hex_74.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBeta
import Definitions.hex_b3.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBdd
import Definitions.hex_ce.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5

theorem Formalism.FourierDecayAlt.P.CutSE.rd_pow_le (x : ℝ) (hx : 0 ≤ x) (N : ℕ) : (1 + x) ^ N ≤ 2 ^ N * (1 + x ^ N) := by sorry
