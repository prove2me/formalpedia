-- Prove2me | Theorems.hex_d7.hex_61.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_wtVS
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_wtVS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:06:16.702233+00:00
-- url     : https://prove2.me/theorems/d76134e7-24f3-5525-af1e-9935c1df42f7
-- title:
--   Pf: sum wt VS
-- statement:
--   The Pf construction uses the sum wt VS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L123-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L123-L130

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
variable {n' r K : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_wtVS (f : Fin (r + K) → ℕ) (t : Fin n') :
    ∑ c : Fin (r + K), f c * wtVS (t, c) =
      if Even t.val then ∑ c : Fin K, f (Fin.natAdd r c) else ∑ c : Fin r, f (Fin.castAdd K c) := by sorry
