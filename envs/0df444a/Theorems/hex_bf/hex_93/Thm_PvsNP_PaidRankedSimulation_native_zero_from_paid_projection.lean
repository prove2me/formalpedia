-- Prove2me | Theorems.hex_bf.hex_93.Thm_PvsNP_PaidRankedSimulation_native_zero_from_paid_projection
-- name    : PvsNP.PaidRankedSimulation.native_zero_from_paid_projection
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T06:23:28.063628+00:00
-- url     : https://prove2.me/theorems/bf93f96a-1225-56ad-8aa9-c58c90bea20a
-- title:
--   A proof clock with zero-cost internal steps preserves a native deadline
-- statement:
--   A proof state projects to a configuration of the original native machine. Every proof step projects to exactly its declared number of native ticks, which may be zero. Before a certified zero event, each nonterminal proof step preserves the invariant, decreases a natural ranking, and reduces its remaining native budget by at least the declared charge. The terminal certificate checks a real zero-emitting tick and reserves one remaining tick for it. From a proof state projecting to the native start with budget at most $T$, the native machine emits zero by $T$.
-- source:
--   Ranked native symbolic certificates, https://prove2.me/theorems/4d82076c-348c-5fd0-90e1-69cb93e0d14b .

import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic
import Mathlib

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

theorem PvsNP.PaidRankedSimulation.native_zero_from_paid_projection (d : Desc) (x : List ℕ) (T : ℕ)
    {S : Type*} (next : S → S) (charge : S → ℕ) (project : S → SCfg)
    (projects : ∀ s, project (next s) =
      ((fun c => (step d x c).1)^[charge s]) (project s))
    (invariant : S → Prop) (rank budget : S → ℕ)
    (progress : ∀ s, invariant s →
      ((step d x (project s)).2 = some 0 ∧ 0 < budget s) ∨
      (invariant (next s) ∧ rank (next s) < rank s ∧ charge s + budget (next s) ≤ budget s))
    (start : S) (initial : invariant start) (startConfig : project start = init d)
    (nativeBudget : budget start ≤ T) :
    0 ∈ (simulate d x T).1 := by sorry
