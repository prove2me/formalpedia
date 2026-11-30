-- Prove2me | Theorems.hex_71.hex_ae.Thm_Formalism_MainNotions_N_PreambleDegrees_finrank_maxUnramifiedSubfield_padicFinExt_pos
-- name    : Formalism.MainNotions.N.PreambleDegrees.finrank_maxUnramifiedSubfield_padicFinExt_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:22:29.075929+00:00
-- url     : https://prove2.me/theorems/71ae398d-e076-4d2f-bc3e-6a888136b24c
-- title:
--   Preamble Degrees: finrank max Unramified Subfield padic Fin Ext pos
-- statement:
--   The Preamble Degrees construction uses the finrank max Unramified Subfield padic Fin Ext pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L35-L40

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

theorem Formalism.MainNotions.N.PreambleDegrees.finrank_maxUnramifiedSubfield_padicFinExt_pos (K : FinExt l) : 0 < finrank ℚ_[l] ↥(K0 K) := by sorry
