-- Prove2me | Theorems.hex_91.hex_27.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_qminorOp
-- name    : Formalism.FourierDecayAlt.P.PBG.presGV_qminorOp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:14:45.342059+00:00
-- url     : https://prove2.me/theorems/9127c16d-b333-4d89-befa-16049cdf58a2
-- title:
--   PBG: pres GV qminor Op
-- statement:
--   The PBG construction uses the pres GV qminor Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L29-L40

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem Formalism.FourierDecayAlt.P.PBG.presGV_qminorOp {t : ℕ} (p q : Fin t → Fin (2 * ρ + k + 1)) (u : ℂ) :
    PresGV (qminorOp (Q.EH k ρ) p q u : (B.Mat k ρ → V) → (B.Mat k ρ → V)) := by sorry
