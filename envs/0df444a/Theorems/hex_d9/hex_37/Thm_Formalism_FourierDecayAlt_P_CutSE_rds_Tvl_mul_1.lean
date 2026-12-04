-- Prove2me | Theorems.hex_d9.hex_37.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_Tvl_mul_1
-- name    : Formalism.FourierDecayAlt.P.CutSE.rds_Tvl_mul_1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:20:08.830149+00:00
-- url     : https://prove2.me/theorems/d937d5f6-b7e2-5fbc-bca9-6573384ae516
-- title:
--   Cut SE: rds Tvl mul 1
-- statement:
--   The Cut SE construction uses the rds Tvl mul 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSARad.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSARad.lean#L50-L52

import Definitions.hex_97.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSOpA
import Definitions.hex_d3.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSARad
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} (L : R.LevelData A r)

theorem Formalism.FourierDecayAlt.P.CutSE.rds_Tvl_mul_1 (Y : ℂ) (l : Fin r) (V : Matrix (Fin 2) (Fin 2) A) :
    (L.Tvl Y l * V) 1 0 = L.cbi l * V 0 0 := by sorry
