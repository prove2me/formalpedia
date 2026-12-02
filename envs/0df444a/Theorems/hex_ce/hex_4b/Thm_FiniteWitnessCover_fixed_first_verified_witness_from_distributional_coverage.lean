-- Prove2me | Theorems.hex_ce.hex_4b.Thm_FiniteWitnessCover_fixed_first_verified_witness_from_distributional_coverage
-- name    : FiniteWitnessCover.fixed_first_verified_witness_from_distributional_coverage
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T15:38:17.740481+00:00
-- url     : https://prove2.me/theorems/ce4bc5ce-16e2-5d16-bc8c-82c1c1386703
-- title:
--   From distributional witness coverage to one fixed verified selector at each length
-- statement:
--   Let D be a set of n-bit positive inputs and let candidate producers be tested by a sound witness verifier. For each nonzero nonnegative weighting of D, suppose some candidate verifies at least 1/k of its weight. Then there is a single list of at most k(n+1) candidates such that selecting the first verified witness succeeds on exactly D, and every returned witness verifies. For SAT, polynomial bounds on k and the verified candidate circuits give the usual conditional nonuniform witness selector. The hypothesis is not asserted for SAT.
-- source:
--   A finite conditional distribution-to-cover amplification statement; self-contained proof by repeated halving on uncovered inputs.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open scoped BigOperators

theorem FiniteWitnessCover.fixed_first_verified_witness_from_distributional_coverage {C W : Type} (n k : Nat) (hk : k>0) (D : Finset (Fin n → Bool))
    (cand : C → (Fin n → Bool) → W) (valid : (Fin n → Bool) → W → Bool)
    (sound : ∀ x w, valid x w=true → x∈D)
    (cover : ∀ μ : (Fin n → Bool) → ℝ, (∀ x, 0≤μ x) → 0 < ∑x∈D,μ x →
      ∃ c : C, (∑x∈D,μ x) ≤ k*(∑x∈D, if valid x (cand c x) then μ x else 0)) :
    ∃ cs : List C, cs.length≤k*(n+1) ∧ ∀ x,
      let w := (cs.find? (fun c => valid x (cand c x))).map (fun c => cand c x)
      w.isSome = decide (x∈D) ∧ ∀ v, w=some v → valid x v=true := by sorry
