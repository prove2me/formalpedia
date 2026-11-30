-- Prove2me | Theorems.hex_cb.hex_c2.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_sort
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_sort
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:46.590056+00:00
-- url     : https://prove2.me/theorems/cbc2a9d2-ba24-5751-a254-1518b28b34f2
-- title:
--   Extremal Projector: cn sort
-- statement:
--   The Extremal Projector construction uses the cn sort property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L159-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/IdxOfAppendSecond.lean#L159-L247

import Definitions.hex_61.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnNOOfNormal
import Definitions.hex_01.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_IdxOfAppendSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}

theorem Formalism.MainNotions.G.ExtremalProjector.cn_sort {j : ℕ} : ∀ (m : ℕ) (l : List (Fin n × Fin n)), NO n j l → meas j l < m →
    ∃ lF lG, Steps n l (lF ++ lG) ∧ NO n j (lF ++ lG) ∧ (∀ r ∈ lF, r.1.val = j) ∧ (∀ r ∈ lG, r.1.val ≠ j) := by sorry
