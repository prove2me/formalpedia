-- Prove2me | Theorems.hex_79.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutBP_GLG_zpow_two_nat
-- name    : Formalism.FourierDecayAlt.P.CutBP.GLG.zpow_two_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:35:19.246735+00:00
-- url     : https://prove2.me/theorems/795ebda1-54d1-5afc-82a2-a9ed4a0a2dae
-- title:
--   GLG: zpow two nat
-- statement:
--   The GLG construction uses the zpow two nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGermW.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermLowGermW.lean#L10-L12

import Definitions.hex_86.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLow
import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_91.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowGermW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GLG
open Formalism.FourierDecayAlt
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.GLG.zpow_two_nat (x : ℝ) (e : ℤ) (n : ℕ) (he : e = 2 * (n : ℤ)) : x ^ e = (x ^ n) ^ 2 := by sorry
