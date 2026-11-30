-- Prove2me | Theorems.hex_9a.hex_bc.Thm_Formalism_MainNotions_SelectionLemmas_Pf_vsDeg_sum
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.vsDeg_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:45:43.492136+00:00
-- url     : https://prove2.me/theorems/9abc20bd-99b6-562c-80b8-011c5d0cc721
-- title:
--   Pf: vs Deg sum
-- statement:
--   The Pf construction uses the vs Deg sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L481-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L481-L487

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

theorem Formalism.MainNotions.SelectionLemmas.Pf.vsDeg_sum (m : Fin n' × Fin (r + K) →₀ ℕ) :
    vsDeg m = ∑ t : Fin n', ∑ c : Fin (r + K), m (t, c) * wtVS (t, c) := by sorry
