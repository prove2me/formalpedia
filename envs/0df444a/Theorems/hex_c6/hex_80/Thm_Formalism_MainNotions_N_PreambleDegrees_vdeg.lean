-- Prove2me | Theorems.hex_c6.hex_80.Thm_Formalism_MainNotions_N_PreambleDegrees_vdeg
-- name    : Formalism.MainNotions.N.PreambleDegrees.vdeg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:05:30.052361+00:00
-- url     : https://prove2.me/theorems/c680aafa-51f2-5b85-bc5d-296545bdef20
-- title:
--   Preamble Degrees: vdeg
-- statement:
--   The Preamble Degrees construction uses the vdeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L100-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L100-L110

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

theorem Formalism.MainNotions.N.PreambleDegrees.vdeg (K : FinExt l) {m : ℕ} (hm : 0 < m) :
    padicValNat l (finrank ℚ_[l] ↥(Ks K m)) - padicValNat l (finrank ℚ_[l] ↥(Ks K 1)) = m - 1 := by sorry
