-- Prove2me | Theorems.hex_91.hex_99.Thm_SmaleNinth_real_lp_decision_of_marked_kernel
-- name    : SmaleNinth.real_lp_decision_of_marked_kernel
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:50:13.993868+00:00
-- url     : https://prove2.me/theorems/9199cf3c-28a7-5e68-8c9a-77ee93c80729
-- title:
--   Compile a real marked-kernel decider into strongly polynomial LP feasibility
-- statement:
--   A fixed native RAM deciding whether an explicitly given real kernel contains a nonnegative vector with positive first coordinate can be compiled into a fixed native RAM deciding arbitrary real LP feasibility within a dimension-polynomial clock.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Optimization/LinearProgramming/Recovery/InitialPair.lean

import Definitions.hex_66.hex_45.Def_OAILP_Geometry_GramEncoding
import Definitions.hex_c4.hex_b7.Def_OAILP_Specification
import Mathlib.Data.Real.Basic

open Matrix OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.Geometry
open scoped Matrix

theorem SmaleNinth.real_lp_decision_of_marked_kernel (p : RAM.Program) (c e : ℕ)
    (checks : ∀ (h n : ℕ) (hn : 0 < n) (M : Matrix (Fin h) (Fin n) ℝ),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ, k ≤ RAM.polyBound c e (h+n) ∧
        RAM.Trace p (RAM.start [h,n] (encodedGramInput M)) k t ∧
        ∃ bit : Bool, (t (Fin.last k)).output = some bit.toNat ∧
          (bit = true ↔ ∃ z : Fin n → ℝ, M *ᵥ z = 0 ∧ 0 ≤ z ∧ 0 < z ⟨0,hn⟩)) :
    ∃ (q : RAM.Program) (C E : ℕ), ∀ (m d : ℕ), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ),
      ∃ k, ∃ t : Fin (k+1) → RAM.State ℝ,
        RAM.Trace q (RAM.start [m,d] (lpInput A b)) k t ∧ k ≤ RAM.polyBound C E (m+d) ∧
        ∃ tag : ℕ, (t (Fin.last k)).output = some tag ∧ (tag = 0 ↔ ∃ x, Feasible A b x) := by sorry
