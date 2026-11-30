-- Prove2me | Theorems.hex_78.hex_ed.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_expC_of
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.expC_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:38:42.741618+00:00
-- url     : https://prove2.me/theorems/78edd547-6755-5cbc-bfd2-141536723302
-- title:
--   S9: exp C of
-- statement:
--   The S9 construction uses the exp C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L187-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L187-L197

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.expC_of (l : ℕ) (hl : 11 ≤ l) (h η S s e : ℕ) (hs : (s : ℝ) ≤ cocyclesToWachVectorsExponent l h η S)
    (he : (e : ℝ) ≤ wachVectorSubmoduleChainExponent l h η S) : ExpC l h η S (e + s) := by sorry
