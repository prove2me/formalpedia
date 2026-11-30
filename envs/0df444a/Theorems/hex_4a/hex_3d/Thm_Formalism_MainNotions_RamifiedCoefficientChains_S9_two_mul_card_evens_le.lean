-- Prove2me | Theorems.hex_4a.hex_3d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_two_mul_card_evens_le
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.two_mul_card_evens_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:36:54.441486+00:00
-- url     : https://prove2.me/theorems/4a3d8458-085b-5e45-a715-88f0fd25c127
-- title:
--   S9: two mul card evens le
-- statement:
--   The S9 construction uses the two mul card evens le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L152-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L152-L168

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.two_mul_card_evens_le {n : ℕ} [NeZero n] (hn : Even n) (d : ℕ) :
    2 * (evens n d).card ≤ n := by sorry
