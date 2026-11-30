-- Prove2me | Theorems.hex_c4.hex_f1.Thm_Formalism_MainNotions_TaylorLogMetric_AdmF_of
-- name    : Formalism.MainNotions.TaylorLogMetric.AdmF_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:39:05.028578+00:00
-- url     : https://prove2.me/theorems/c4f153cc-7f55-4680-be2d-d81e60e3005a
-- title:
--   Taylor Log Metric: Adm F of
-- statement:
--   The Taylor Log Metric construction uses the Adm F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L156-L159

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.TaylorLogMetric.AdmF_of {eps : ℝ} (Fm : FamP eps)
    (h : ∀ x (i : Fm.Ix x), UnusedSlot33.Conclusion1 (Fm.D x i)) : TaylorLogMetric.AdmF Fm := by sorry
