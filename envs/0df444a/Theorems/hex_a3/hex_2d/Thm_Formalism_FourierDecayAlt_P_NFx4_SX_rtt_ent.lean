-- Prove2me | Theorems.hex_a3.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rtt_ent
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.rtt_ent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:07:22.531423+00:00
-- url     : https://prove2.me/theorems/a32dcc0e-4cb9-49bf-9298-f324189ddb06
-- title:
--   SX: rtt ent
-- statement:
--   The SX construction uses the rtt ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1982-L1985
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1982-L1985

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.NFx4.SX.rtt_ent (d : Q.NFData P A) (hS : Wd.IsStart d.QQ (M.qC P)) (u v : ℂ) (i j k l : Fin 2) :
    (u - v) • (d.QQ u i j * d.QQ v k l - d.QQ v k l * d.QQ u i j) =
      d.QQ u k j * d.QQ v i l - d.QQ v k j * d.QQ u i l := by sorry
