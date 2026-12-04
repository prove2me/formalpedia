-- Prove2me | Theorems.hex_a1.hex_5f.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_sqrt_zpow_two_mul
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.sqrt_zpow_two_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:45.151474+00:00
-- url     : https://prove2.me/theorems/a15fb68a-9349-5835-928e-00e55fac7101
-- title:
--   Form Norm Sum Identities: sqrt zpow two mul
-- statement:
--   The Form Norm Sum Identities construction uses the sqrt zpow two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L171-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GermConstant.lean#L171-L172

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.sqrt_zpow_two_mul (y : ℝ) (hy : 0 ≤ y) (a b : ℤ) : √(y ^ (2 * a * b)) = y ^ (a * b) := by sorry
