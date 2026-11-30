-- Prove2me | Theorems.hex_5c.hex_4b.Thm_Formalism_MainNotions_UnusedSlot80_LG_bs_ode
-- name    : Formalism.MainNotions.UnusedSlot80.LG.bs_ode
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:54:15.346276+00:00
-- url     : https://prove2.me/theorems/5c4bd8d1-12b0-5253-b642-7e8ab4c67ede
-- title:
--   LG: bs ode
-- statement:
--   The LG construction uses the bs ode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L168-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L168-L182

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.UnusedSlot80.LG.bs_ode (r : R) :
    (1 + X) * derivative O (binomialSeries O r) =
      algebraMap O (PowerSeries O) (algebraMap R O r) * binomialSeries O r := by sorry
