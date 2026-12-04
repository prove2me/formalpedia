-- Prove2me | Theorems.hex_ad.hex_06.Thm_Formalism_FourierDecayAlt_P_CutSE_hsVec_smul_rd
-- name    : Formalism.FourierDecayAlt.P.CutSE.hsVec_smul_rd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:23.142346+00:00
-- url     : https://prove2.me/theorems/ad06ce24-73a0-5b64-b18f-d9097a41fad8
-- title:
--   Cut SE: hs Vec smul rd
-- statement:
--   The Cut SE construction uses the hs Vec smul rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDBdd.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDBdd.lean#L18-L22

import Definitions.hex_b6.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERD
import Definitions.hex_b3.hex_0c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDBdd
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

theorem Formalism.FourierDecayAlt.P.CutSE.hsVec_smul_rd {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (c : ℂ) (A : Wq →L[ℂ] Wp) :
    B.hsVec (c • A) = c • B.hsVec A := by sorry
