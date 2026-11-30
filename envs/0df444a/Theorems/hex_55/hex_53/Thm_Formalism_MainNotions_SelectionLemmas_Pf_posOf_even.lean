-- Prove2me | Theorems.hex_55.hex_53.Thm_Formalism_MainNotions_SelectionLemmas_Pf_posOf_even
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.posOf_even
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:59:31.003475+00:00
-- url     : https://prove2.me/theorems/5553a61e-4d8f-5c24-845b-a6749d0bd9a0
-- title:
--   Pf: pos Of even
-- statement:
--   The Pf construction uses the pos Of even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L75-L84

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.posOf_even {n' : ℕ} [NeZero n'] (he : Even n') (x : ℤ) : Even (posOf n' x).val ↔ Even x := by sorry
