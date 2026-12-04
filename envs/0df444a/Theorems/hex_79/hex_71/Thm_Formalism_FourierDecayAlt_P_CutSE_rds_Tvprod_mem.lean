-- Prove2me | Theorems.hex_79.hex_71.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_Tvprod_mem
-- name    : Formalism.FourierDecayAlt.P.CutSE.rds_Tvprod_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:00:47.904432+00:00
-- url     : https://prove2.me/theorems/7971b023-577f-5968-bf57-f348311a5b66
-- title:
--   Cut SE: rds Tvprod mem
-- statement:
--   The Cut SE construction uses the rds Tvprod mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L326-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L326-L330

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)
variable {r : ℕ} (L : R.LevelData A r)

theorem Formalism.FourierDecayAlt.P.CutSE.rds_Tvprod_mem (hp : ∀ l, L.pb l ∈ S) (hc : ∀ l, L.cb l ∈ S) (hci : ∀ l, L.cbi l ∈ S) (Y : ℂ) :
    ∀ i j, L.Tvprod Y i j ∈ S := by sorry
