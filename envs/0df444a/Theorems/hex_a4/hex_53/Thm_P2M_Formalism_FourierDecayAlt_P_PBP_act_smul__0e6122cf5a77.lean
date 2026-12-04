-- Prove2me | Theorems.hex_a4.hex_53.Thm_P2M_Formalism_FourierDecayAlt_P_PBP_act_smul__0e6122cf5a77
-- name    : P2M_Formalism_FourierDecayAlt_P_PBP_act_smul__0e6122cf5a77
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:35:15.321781+00:00
-- url     : https://prove2.me/theorems/a4537be1-4b77-5213-8d98-3054b0069bdb
-- title:
--   P2 M Formalism Fourier Decay Alt P PBP act smul  0e6122cf5a77: P2 M Formalism Fourier Decay Alt P PBP act smul  0e6122cf5a77
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBP act smul  0e6122cf5a77 construction uses the P2 M Formalism Fourier Decay Alt P PBP act smul  0e6122cf5a77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbRadHeadOf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbRadHeadOf.lean#L21-L24

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialTransportPlus
import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_db.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbRadHeadOf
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)} {S : Type} [Fintype S] [DecidableEq S]

theorem P2M_Formalism_FourierDecayAlt_P_PBP_act_smul__0e6122cf5a77 (M : Wd.SlopeTestRemainingChoices S (Pr (RadSp k r z z' π π'))) (x : Wd.Ix S → RadSp k r z z' π π') (a : ℂ) :
    P5.act M (fun e => a • x e) = fun e => a • P5.act M x e := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBP».«act_smul'» := P2M_Formalism_FourierDecayAlt_P_PBP_act_smul__0e6122cf5a77
