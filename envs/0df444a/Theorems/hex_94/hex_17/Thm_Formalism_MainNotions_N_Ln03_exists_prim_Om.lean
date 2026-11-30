-- Prove2me | Theorems.hex_94.hex_17.Thm_Formalism_MainNotions_N_Ln03_exists_prim_Om
-- name    : Formalism.MainNotions.N.Ln03.exists_prim_Om
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:09.642923+00:00
-- url     : https://prove2.me/theorems/94172ddb-2c91-59c0-9a0d-86773845d277
-- title:
--   Ln03: exists prim Om
-- statement:
--   The Ln03 construction uses the exists prim Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryOfDeRham.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalCorollaryOfDeRham.lean#L40-L45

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

theorem Formalism.MainNotions.N.Ln03.exists_prim_Om (m : ℕ) : ∃ x : Om l, IsPrimitiveRoot x (l ^ m) := by sorry
