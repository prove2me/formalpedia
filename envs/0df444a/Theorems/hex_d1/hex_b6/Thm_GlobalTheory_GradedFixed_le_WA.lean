-- Prove2me | Theorems.hex_d1.hex_b6.Thm_GlobalTheory_GradedFixed_le_WA
-- name    : GlobalTheory.GradedFixed.le_WA
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:10:20.048555+00:00
-- url     : https://prove2.me/theorems/d1b63e71-a5d2-4609-8cbc-59c1fe9169f2
-- title:
--   Graded Fixed: le WA
-- statement:
--   The Graded Fixed construction uses the le WA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FixedMemOfOrbitHeight.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FixedMemOfOrbitHeight.lean#L14-L15

import Mathlib
import Definitions.hex_1a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FixedMemOfOrbitHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule MulAction
open GlobalTheory GlobalTheory.GradedFixed
variable {G ι M : Type} [Group G] [MulAction G ι] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.GradedFixed.le_WA (V : ι → Submodule ℂ M) {A : Set ι} {j : ι} (hj : j ∈ A) : V j ≤ WA V A := by sorry
