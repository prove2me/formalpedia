-- Prove2me | Theorems.hex_be.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_LG_phi_pow_bs
-- name    : Formalism.MainNotions.UnusedSlot80.LG.phi_pow_bs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:54:59.799264+00:00
-- url     : https://prove2.me/theorems/be3e2285-d3ab-57e3-b201-4cecd6af16d7
-- title:
--   LG: phi pow bs
-- statement:
--   The LG construction uses the phi pow bs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L315-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L315-L320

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
variable (φ₀ τ : PowerSeries O →ₐ[O] PowerSeries O) (l : ℕ) (hl : 2 ≤ l)
  (hφ : φ₀ X = (1 + X) ^ l - 1)
include hl hφ

theorem Formalism.MainNotions.UnusedSlot80.LG.phi_pow_bs : ∀ (k : ℕ) (m : R),
    (φ₀ ^ k) (binomialSeries O m) = binomialSeries O ((l : R) ^ k * m)
  := by sorry
