-- Prove2me | Theorems.hex_a3.hex_08.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_injective
-- name    : Formalism.MainNotions.Gaps.LevGap.diagMap_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:40:57.202233+00:00
-- url     : https://prove2.me/theorems/a30896ce-b9a9-5924-976e-8ca2c986e022
-- title:
--   Lev Gap: diag Map injective
-- statement:
--   The Lev Gap construction uses the diag Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapLat.lean#L26-L31

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.LevGap.diagMap_injective {a : n → E} (ha : ∀ i, a i ≠ 0) : Function.Injective (diagMap a) := by sorry
