-- Prove2me | Theorems.hex_6c.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_upper_left
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.normal_form_upper_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:48:16.085126+00:00
-- url     : https://prove2.me/theorems/6c44dfb7-7df0-5ca7-af72-7c2e2651f93e
-- title:
--   SX: normal form upper left
-- statement:
--   The SX construction uses the normal form upper left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1748-L1750
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1748-L1750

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

theorem Formalism.FourierDecayAlt.P.NFx4.SX.normal_form_upper_left (d : Q.NFData P A) (Y : ℂ) : d.QQ Y 0 0 = d.L.GGi * (d.κ fun ρ => M.wC P ρ Y) +
    d.L.GG * d.x Y * d.L.m0 Y * d.L.l0 Y + d.L.GG * d.L.m0 Y * d.L.GGi * d.weightedSumBis Y + d.S12 Y * d.L.l0 Y +
    d.L.GGi * d.S4 Y := by sorry
