-- Prove2me | Theorems.hex_99.hex_9b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_lower_determinant_relation
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.lower_determinant_relation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:04:19.023157+00:00
-- url     : https://prove2.me/theorems/999bf52f-7d21-5bf7-9050-2d710e0b3634
-- title:
--   SX: lower determinant relation
-- statement:
--   The SX construction uses the lower determinant relation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1755-L1759
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1755-L1759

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

theorem Formalism.FourierDecayAlt.P.NFx4.SX.lower_determinant_relation (d : Q.NFData P A) (hS : Wd.IsStart d.QQ (M.qC P)) (Y : ℂ) :
    d.QQ Y 1 0 * d.QQ (Y + 1) 0 1 - d.QQ Y 1 1 * d.QQ (Y + 1) 0 0 = -algebraMap ℂ A (M.qC P Y) := by sorry
