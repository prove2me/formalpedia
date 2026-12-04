-- Prove2me | Theorems.hex_90.hex_ee.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_kSc_le_b
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.kSc_le_b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:21:43.997652+00:00
-- url     : https://prove2.me/theorems/90eedb4d-371e-50b2-95f6-274ca4a69a8e
-- title:
--   RBCompl3: k Sc le b
-- statement:
--   The RBCompl3 construction uses the k Sc le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L155-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L155-L174

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.kSc_le_b (D : D7) (L : SizeData₂ D) (S : SizesAt L) : (D.R.k : ℝ) * L.Sc ≤ L.sc.b := by sorry
