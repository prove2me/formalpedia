-- Prove2me | Theorems.hex_af.hex_f3.Thm_Formalism_MainNotions_UnusedSlot80_LG_subst_bs
-- name    : Formalism.MainNotions.UnusedSlot80.LG.subst_bs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:55:06.948921+00:00
-- url     : https://prove2.me/theorems/aff3c9ae-835d-5a13-9e90-19cfff5c1447
-- title:
--   LG: subst bs
-- statement:
--   The LG construction uses the subst bs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L217-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L217-L248

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]

theorem Formalism.MainNotions.UnusedSlot80.LG.subst_bs (l : ℕ) (hl : 1 ≤ l) (r : R) :
    subst ((1 + X) ^ l - 1 : PowerSeries O) (binomialSeries O r) = binomialSeries O ((l : R) * r) := by sorry
