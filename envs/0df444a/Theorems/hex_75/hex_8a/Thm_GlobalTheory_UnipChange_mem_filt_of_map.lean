-- Prove2me | Theorems.hex_75.hex_8a.Thm_GlobalTheory_UnipChange_mem_filt_of_map
-- name    : GlobalTheory.UnipChange.mem_filt_of_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T21:25:29.049634+00:00
-- url     : https://prove2.me/theorems/758a9fb6-c2b1-4f03-ba22-2dfae25eb6c0
-- title:
--   Unip Change: mem filt of map
-- statement:
--   The Unip Change construction uses the mem filt of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitriangularMapInduction.lean#L240-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitriangularMapInduction.lean#L240-L253

import Mathlib
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitriangularMapInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Pointwise
open GlobalTheory GlobalTheory.UnipChange
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointRadical
variable {k : Type} [Field k] {r : ℕ} {b : Fin r → ℕ}

theorem GlobalTheory.UnipChange.mem_filt_of_map (L : lieRadical k b ≃ₗ[k] lieRadical k b)
    (hL : ∀ t (X : lieRadical k b), X.1 ∈ filt k b t → (L X).1 ∈ filt k b t)
    (t : ℕ) (X : lieRadical k b) (hX : (L X).1 ∈ filt k b t) : X.1 ∈ filt k b t := by sorry
