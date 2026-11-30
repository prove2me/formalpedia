-- Prove2me | Theorems.hex_5b.hex_e5.Thm_Formalism_MainNotions_N_Ln03_prim_richLL
-- name    : Formalism.MainNotions.N.Ln03.prim_richLL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:31:39.581313+00:00
-- url     : https://prove2.me/theorems/5be548ff-d481-5bbe-816f-bc35231cca1a
-- title:
--   Ln03: prim rich LL
-- statement:
--   The Ln03 construction uses the prim rich LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryOfDeRham.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryOfDeRham.lean#L47-L52

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfUnramifiedLifting
import Definitions.hex_e1.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryOfDeRham
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln03.prim_richLL (K LL : FinExt l) (m : ℕ) :
    ∃ ζ : ↥(richLL K LL m).1, IsPrimitiveRoot ζ (l ^ m) := by sorry
