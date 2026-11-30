-- Prove2me | Theorems.hex_75.hex_d0.Thm_Formalism_MainNotions_UnusedSlot80_LG_aut_core
-- name    : Formalism.MainNotions.UnusedSlot80.LG.aut_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:54:56.387568+00:00
-- url     : https://prove2.me/theorems/75d0fd0c-5610-535b-90ce-221e8cf53bf2
-- title:
--   LG: aut core
-- statement:
--   The LG construction uses the aut core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L340-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/AnnihilatorLevelsUnramifiedStatement.lean#L340-L396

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
variable [IsDomain O] [CharZero O]
variable (φ₀ τ : PowerSeries O →ₐ[O] PowerSeries O) (l : ℕ) (hl : 2 ≤ l)
  (hφ : φ₀ X = (1 + X) ^ l - 1)
include hl hφ
variable (hcomm : ∀ a, φ₀ (τ a) = τ (φ₀ a)) (h0 : constantCoeff (τ X) = 0)
include hcomm h0

theorem Formalism.MainNotions.UnusedSlot80.LG.aut_core (c m : R) (k : ℕ) (hc : c = 1 + (l : R) ^ k * m)
    (h1 : coeff 1 (τ X) = algebraMap R O c) :
    (∀ f, ∃ H, τ f - f = ((1 + X) ^ (l ^ k) - 1) * H) ∧
    (∀ P Rr : PowerSeries O, P * Rr = (1 + X) ^ (l ^ k) - 1 →
      ∃ H, τ P - algebraMap O (PowerSeries O) (algebraMap R O c) * P = P ^ 2 * H) := by sorry
