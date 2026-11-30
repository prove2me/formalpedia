-- Prove2me | Theorems.hex_75.hex_38.Thm_Formalism_MainNotions_SelectionLemmas_Pf_ordDeg_eq
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.ordDeg_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:56.601539+00:00
-- url     : https://prove2.me/theorems/7538484e-15d3-58e2-abf5-157ada5f6ba6
-- title:
--   Pf: ord Deg eq
-- statement:
--   The Pf construction uses the ord Deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L315-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/StrictMonoIntExists.lean#L315-L321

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
variable {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K]

theorem Formalism.MainNotions.SelectionLemmas.Pf.ordDeg_eq (he : Even n') (m : ℤ × Fin (r + K) →₀ ℕ) (x : ℤ) :
    ordDeg m x = ∑ c : Fin (r + K), m (x, c) * wtVS (posOf n' x, c) := by sorry
