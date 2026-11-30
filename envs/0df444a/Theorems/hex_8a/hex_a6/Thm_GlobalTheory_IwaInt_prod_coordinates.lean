-- Prove2me | Theorems.hex_8a.hex_a6.Thm_GlobalTheory_IwaInt_prod_coordinates
-- name    : GlobalTheory.IwaInt.prod_coordinates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:44.901123+00:00
-- url     : https://prove2.me/theorems/8aa61670-f5fe-50c2-abf7-53fa8ba36471
-- title:
--   Iwa Int: prod coordinates
-- statement:
--   The Iwa Int construction uses the prod coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L297-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L297-L341

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL

theorem GlobalTheory.IwaInt.prod_coordinates : ∀ (n : ℕ) (ε : Fin n → Bool) (x : Fin n → ℝ), (∀ l, 0 < x l) →
    (∏ t : {t // pV ε t}, x t.1.2.1) = (∏ t : {t // pV ε t}, x t.1.1) ∧
    (∏ t : {t // pW ε t}, x t.1.2.1) / (∏ t : {t // pW ε t}, x t.1.1) = ∏ l, x l ^ (4 * Formalism.REAL.rhoC ε l) := by sorry
