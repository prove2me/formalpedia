-- Prove2me | Theorems.hex_9a.hex_3d.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_mulOp_comm_fn
-- name    : Formalism.FourierDecayAlt.P5.TwistedTransfer.mulOp_comm_fn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:16.056525+00:00
-- url     : https://prove2.me/theorems/9a3dfa5c-1004-5356-8307-68e6411059b7
-- title:
--   Twisted Transfer: mul Op comm fn
-- statement:
--   The Twisted Transfer construction uses the mul Op comm fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TopTwistDensOfWaveQQ.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TopTwistDensOfWaveQQ.lean#L20-L35

import Definitions.hex_63.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsCombineMk
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P5.TwistedTransfer
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P5.TwistedTransfer.mulOp_comm_fn (X : ActualOps k r z z' π π') (W : Module.End ℂ (RadSp k r z z' π π'))
    (m : (Fin r → ℂ) → Mx k r → ℂ) (hW : multiplicationOperator W m) (j : Fin 6) : W * X.fn j = X.fn j * W := by sorry
