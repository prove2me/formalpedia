-- Prove2me | Theorems.hex_d4.hex_7e.Thm_Formalism_MainNotions_N_PreambleDegrees_sqrt_notMem
-- name    : Formalism.MainNotions.N.PreambleDegrees.sqrt_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:32:41.001002+00:00
-- url     : https://prove2.me/theorems/d47e6258-23f0-5842-9661-7ffad0fbd398
-- title:
--   Preamble Degrees: sqrt not Mem
-- statement:
--   The Preamble Degrees construction uses the sqrt not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L42-L59

import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PreambleDegrees
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.PreambleDegrees.Loc Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.PreambleDegrees.sqrt_notMem (y : Om l) (hy : y ^ 2 = -(l : Om l)) : y ∉ MaximalUnramifiedExtension l := by sorry
