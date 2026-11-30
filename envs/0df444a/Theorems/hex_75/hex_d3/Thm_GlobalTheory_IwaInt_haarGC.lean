-- Prove2me | Theorems.hex_75.hex_d3.Thm_GlobalTheory_IwaInt_haarGC
-- name    : GlobalTheory.IwaInt.haarGC
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:42.31757+00:00
-- url     : https://prove2.me/theorems/75d398f4-0d52-464d-b112-15e7f122a20d
-- title:
--   Iwa Int: haar GC
-- statement:
--   The Iwa Int construction uses the haar GC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L415-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L415-L440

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

theorem GlobalTheory.IwaInt.haarGC (ε : Fin n → Bool) :
    ∃ μ : Measure (GC ε), SigmaFinite μ ∧ μ ≠ 0 ∧ μ.IsMulLeftInvariant ∧
      ∀ b : GC ε, b.1 ∈ BC ε → Measure.map (fun x => x * b) μ = μ := by sorry
