-- Prove2me | Theorems.hex_84.hex_6f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_seg_bound
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.seg_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:45:40.884133+00:00
-- url     : https://prove2.me/theorems/846f02bd-e9dc-509a-987b-2d795f507b09
-- title:
--   Pf: seg bound
-- statement:
--   The Pf construction uses the seg bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L446-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L446-L479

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
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r} {p : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.seg_bound (O : Type) [CommRing O] (hX : X.Hyp p K) (j : ℤ) {x : SegRing O r K} (hx : x ∈ X.XXs p K O j)
    {m' : Fin n' × Fin (r + K) →₀ ℕ} (hm' : m' ∈ (phSeg O K p X.F j x).support) :
    (vsDeg m' : ℝ) ≤ ((nonW X.F j).card : ℝ) * B1 X p K := by sorry
