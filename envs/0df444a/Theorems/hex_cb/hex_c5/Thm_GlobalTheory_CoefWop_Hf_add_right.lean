-- Prove2me | Theorems.hex_cb.hex_c5.Thm_GlobalTheory_CoefWop_Hf_add_right
-- name    : GlobalTheory.CoefWop.Hf_add_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:48:42.627356+00:00
-- url     : https://prove2.me/theorems/cbc5e40a-852f-5a15-a823-92fe920bf8b1
-- title:
--   Coef Wop: Hf add right
-- statement:
--   The Coef Wop construction uses the Hf add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L12-L14

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ba.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoefInWeilOperatorTranslateAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.CoefWop

theorem GlobalTheory.CoefWop.Hf_add_right (D : D7) (T : Tor D) {N N' : ℕ} (a b w : VC D N N') :
    Hf D T w (a + b) = Hf D T w a + Hf D T w b := by sorry
