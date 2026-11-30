-- Prove2me | Theorems.hex_9f.hex_e0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_parity_succ
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.parity_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:19:09.252877+00:00
-- url     : https://prove2.me/theorems/9fe0891f-261c-4013-ae35-db75461af43d
-- title:
--   S9: parity succ
-- statement:
--   The S9 construction uses the parity succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L140-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LatticeBoundsOfThreeParts.lean#L140-L150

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.parity_succ {n : ℕ} [NeZero n] (hn : Even n) (d : ℕ) (c : ZMod n) :
    ((c + 1).val + d) % 2 ≠ (c.val + d) % 2 := by sorry
