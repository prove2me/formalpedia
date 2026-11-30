-- Prove2me | Theorems.hex_bf.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_LG_func_unique
-- name    : Formalism.MainNotions.UnusedSlot80.LG.func_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:54:23.243286+00:00
-- url     : https://prove2.me/theorems/bf8faddc-ec0d-5924-94cc-c6fd6ac899eb
-- title:
--   LG: func unique
-- statement:
--   The LG construction uses the func unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L250-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L250-L303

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

theorem Formalism.MainNotions.UnusedSlot80.LG.func_unique (φ₀ : PowerSeries O →ₐ[O] PowerSeries O) (l : ℕ) (hl : 2 ≤ l)
    (hφ : φ₀ X = (1 + X) ^ l - 1) {U V : PowerSeries O}
    (h0U : constantCoeff U = 1) (h0V : constantCoeff V = 1) (h1 : coeff 1 U = coeff 1 V)
    (hU : φ₀ U = U ^ l) (hV : φ₀ V = V ^ l) : U = V := by sorry
