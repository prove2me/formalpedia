-- Prove2me | Theorems.hex_be.hex_78.Thm_Formalism_MainNotions_DIV_Ev_scale
-- name    : Formalism.MainNotions.DIV.Ev.scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:57:09.459258+00:00
-- url     : https://prove2.me/theorems/be78c7cd-8abd-5a36-a1e3-17963e73118f
-- title:
--   Ev: scale
-- statement:
--   The Ev construction uses the scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L58-L63

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}

theorem Formalism.MainNotions.DIV.Ev.scale (c : ℝ) : Ev Fm fun x _ i => c ≤ (Fm.L x i).sc.x := by sorry
