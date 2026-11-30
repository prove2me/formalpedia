-- Prove2me | Theorems.hex_b3.hex_1c.Thm_Formalism_MainNotions_N_LocalShareBounds_ranks_facts
-- name    : Formalism.MainNotions.N.LocalShareBounds.ranks_facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:57:38.331848+00:00
-- url     : https://prove2.me/theorems/b31c8b90-d417-50c1-9166-df60c9ecd77b
-- title:
--   Local Share Bounds: ranks facts
-- statement:
--   The Local Share Bounds construction uses the ranks facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalShareBounds.lean#L71-L77

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}

theorem Formalism.MainNotions.N.LocalShareBounds.ranks_facts (D : D7) : D.R.f ≤ D.R.r ∧ D.R.m ≤ D.R.r ∧ 2 ≤ D.R.f ∧ 6 ≤ D.R.r := by sorry
