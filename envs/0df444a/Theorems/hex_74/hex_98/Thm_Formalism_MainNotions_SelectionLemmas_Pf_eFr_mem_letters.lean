-- Prove2me | Theorems.hex_74.hex_98.Thm_Formalism_MainNotions_SelectionLemmas_Pf_eFr_mem_letters
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.eFr_mem_letters
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:00:03.963072+00:00
-- url     : https://prove2.me/theorems/749888fa-74c5-5111-870b-bc0093326a6b
-- title:
--   Pf: e Fr mem letters
-- statement:
--   The Pf construction uses the e Fr mem letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L408-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L408-L417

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
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
variable {X p K}

theorem Formalism.MainNotions.SelectionLemmas.Pf.eFr_mem_letters [NeZero r] (hX : X.Hyp p K) (j : ℤ) : eFr X.F j ∈ X.F.letters j := by sorry
