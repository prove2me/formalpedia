-- Prove2me | Theorems.hex_57.hex_18.Thm_GlobalTheory_IwaInt_haarBC
-- name    : GlobalTheory.IwaInt.haarBC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:10:27.230268+00:00
-- url     : https://prove2.me/theorems/5718c406-c409-5101-85e6-949b8b6d6d38
-- title:
--   Iwa Int: haar BC
-- statement:
--   The Iwa Int construction uses the haar BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L442-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L442-L477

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
variable {n : ℕ}

theorem GlobalTheory.IwaInt.haarBC (ε : Fin n → Bool) :
    ∃ μ : Measure (BC ε), SigmaFinite μ ∧ μ ≠ 0 ∧ μ.IsMulLeftInvariant ∧
      ∀ b : BC ε, μ = ENNReal.ofReal (∏ l, ‖b.1.1 l l‖ ^ (4 * rhoC ε l)) • Measure.map (fun x => x * b) μ := by sorry
