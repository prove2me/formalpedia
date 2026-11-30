-- Prove2me | Theorems.hex_8e.hex_b6.Thm_SheetDecomposition_coords_of_mem_span
-- name    : SheetDecomposition.coords_of_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:27:09.81022+00:00
-- url     : https://prove2.me/theorems/8eb66ce1-92a0-56bc-aeb2-27318134e13f
-- title:
--   Sheet Decomposition: coords of mem span
-- statement:
--   The Sheet Decomposition construction uses the coords of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkB.lean#L11-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/DegPushFibLinkB.lean#L11-L30

import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA
import Definitions.hex_e0.hex_89.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar Matrix
variable {Ω₀ Ω Ω₃ V : Type} [Field Ω₀] [Field Ω] [Field Ω₃] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem SheetDecomposition.coords_of_mem_span (fn : Ω₀ →+* Ω) (c : Fin r → V) (R : Subring Ω) (A : Set (Fin r → Ω₀)) (P : (Fin r → Ω) → Prop)
    (h0 : P 0) (hadd : ∀ g g', P g → P g' → P (g + g')) (hsm : ∀ a ∈ R, ∀ g, P g → P (a • g))
    (hA : ∀ a ∈ A, P fun l => fn (a l)) {x : V}
    (hx : x ∈ Submodule.span R {w | ∃ a ∈ A, w = ∑ m, fn (a m) • c m}) : ∃ g, P g ∧ x = ∑ l, g l • c l := by sorry
