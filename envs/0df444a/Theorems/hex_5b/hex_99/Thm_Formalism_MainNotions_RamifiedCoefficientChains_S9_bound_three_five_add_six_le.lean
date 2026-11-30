-- Prove2me | Theorems.hex_5b.hex_99.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_bound_three_five_add_six_le
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.bound_three_five_add_six_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:59:06.836828+00:00
-- url     : https://prove2.me/theorems/5b997e00-48e2-5d84-b8dc-41f447b3e113
-- title:
--   S9: bound three five add six le
-- statement:
--   The S9 construction uses the bound three five add six le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L208-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L208-L216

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.bound_three_five_add_six_le (l : ℕ) (hl : 11 ≤ l) (h η S : ℕ) :
    wachVectorLiftingExponent l h η S + B6 l h η S ≤ wachVectorSubmoduleChainExponent l h η S := by sorry
