-- Prove2me | Theorems.hex_ab.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBG_presGV_chat2L
-- name    : Formalism.FourierDecayAlt.P.PBG.presGV_chat2L
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:35.34549+00:00
-- url     : https://prove2.me/theorems/abb5557e-1a7e-5754-aaa0-13ab973caaa9
-- title:
--   PBG: pres GV chat2 L
-- statement:
--   The PBG construction uses the pres GV chat2 L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGCongr.lean#L49-L57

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

theorem Formalism.FourierDecayAlt.P.PBG.presGV_chat2L {t : ℕ} (pos : Fin t → Fin (2 * ρ + k + 1)) (u : ℂ) (a a' β β' : B.Mat k ρ → Fin t → ℂ) :
    PresGV (Q.chat2L (Q.EH k ρ) pos u a a' β β' : (B.Mat k ρ → V) → (B.Mat k ρ → V)) := by sorry
