-- Prove2me | Theorems.hex_89.hex_ea.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_mem_range_of_sol
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.mem_range_of_sol
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:31:44.902456+00:00
-- url     : https://prove2.me/theorems/89ea216b-21f9-42c0-adeb-b92837e90a88
-- title:
--   G8: mem range of sol
-- statement:
--   The G8 construction uses the mem range of sol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/MemRangeOfSol.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/MemRangeOfSol.lean#L9-L29

import Mathlib
import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.mem_range_of_sol {m d J : Type*} [Fintype m] [Fintype d] (M : J → Matrix m m k) (B : Matrix m d k)
    (hB : ∀ v : m → k, (∀ j, M j *ᵥ v = 0) → ∃ w, B *ᵥ w = v) (x : m → C)
    (hx : ∀ j, (M j).map (algebraMap k C) *ᵥ x = 0) : ∃ z : d → C, B.map (algebraMap k C) *ᵥ z = x := by sorry
