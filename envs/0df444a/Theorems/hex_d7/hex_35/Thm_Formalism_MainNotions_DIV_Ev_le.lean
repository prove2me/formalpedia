-- Prove2me | Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
-- name    : Formalism.MainNotions.DIV.Ev.le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:40:06.02905+00:00
-- url     : https://prove2.me/theorems/d735c2fa-b92d-4a7a-9add-4ad562095fa2
-- title:
--   Ev: le
-- statement:
--   The Ev construction uses the le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L53-L56

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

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

theorem Formalism.MainNotions.DIV.Ev.le {P : ∀ x, Fm.Ix x → Prop} (h : Ev Fm fun x _ i => P x i) : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ i, P x i := by sorry
