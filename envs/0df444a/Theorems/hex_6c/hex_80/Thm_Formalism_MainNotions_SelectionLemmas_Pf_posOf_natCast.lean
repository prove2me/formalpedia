-- Prove2me | Theorems.hex_6c.hex_80.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_natCast
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.posOf_natCast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:31.271661+00:00
-- url     : https://prove2.me/theorems/6c80a1ef-71b9-51df-bb93-7491a3346723
-- title:
--   Pf: pos Of nat Cast
-- statement:
--   The Pf construction uses the pos Of nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L86-L90

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.posOf_natCast {n' : ℕ} [NeZero n'] (t : Fin n') : posOf n' (t.val : ℤ) = t := by sorry
