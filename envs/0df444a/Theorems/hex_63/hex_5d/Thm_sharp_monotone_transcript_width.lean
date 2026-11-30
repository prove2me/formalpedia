-- Prove2me | Theorems.hex_63.hex_5d.Thm_sharp_monotone_transcript_width
-- name    : sharp_monotone_transcript_width
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:39:43.995437+00:00
-- url     : https://prove2.me/theorems/635d71c7-4f48-5474-99bc-8f44e2b9008f
-- title:
--   Sharp minimax width for monotone queries with a shared integer budget
-- statement:
--   For finitely many monotone segments with prescribed endpoints, let each weight be the segment length times its endpoint rise. With at most q deterministic exact queries, the optimal worst-case width for the sum of integrals is the minimum of the sum of the weights divided by one plus the per-segment query counts, over all integer allocations with total at most q. Independently varying the position of one jump in each cell realizes all intermediate transcript-consistent integrals.
-- source:
--   Formalized research result, inventory entry S03-06.

import Definitions.hex_8f.hex_ef.Def_B66S0306
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
open MonotoneTranscript

theorem sharp_monotone_transcript_width {I : Type*} [Fintype I] (W : I → ℝ) (hW : ∀ i,0≤W i) (q : ℕ) : (∀ (k : ℕ) (x y : Mesh k), Set.range (area x y) = Set.Icc (area x y (fun _ => ⟨0,by constructor <;> norm_num⟩)) (area x y (fun _ => ⟨1,by constructor <;> norm_num⟩)) ∧ area x y (fun _ => ⟨1,by constructor <;> norm_num⟩) - area x y (fun _ => ⟨0,by constructor <;> norm_num⟩) = width x y) ∧ (∃ b : Budget I q, (∀ b' : Budget I q,objective W b≤objective W b') ∧ (∀ (b' : Budget I q) (x : (i : I) → Mesh (b'.count i)), objective W b≤jointWidth W b' x x) ∧ (∃ x : (i : I) → Mesh (b.count i),∀ y : (i : I) → Reply (b.count i), jointWidth W b x y=objective W b)) := by sorry
