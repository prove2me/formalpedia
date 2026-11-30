-- Prove2me | Theorems.hex_9e.hex_c3.Thm_AvramDividend_Classical_avram_a07_remove_cutoff_controlled_jump_kernel
-- name    : AvramDividend.Classical.avram_a07_remove_cutoff_controlled_jump_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:58:02.568046+00:00
-- url     : https://prove2.me/theorems/9ec34db1-7765-5de3-b9ea-db31c0ae73e0
-- title:
--   Remove controlled jump cutoff under bounded quadratic energy
-- statement:
--   Remove a continuous jump cutoff using squared-energy control. The complementary actual jump series is absolutely summable and its norm is bounded by epsilon times total squared jumps. The complementary grid sum is bounded by epsilon times mesh quadratic energy. Combining these with fixed-cutoff convergence proves full convergence.
-- source:
--   Protter (2005), II.7 Theorem 32; complementary finite-jump and grid estimates.

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
open Filter Set
open scoped Topology
noncomputable section

theorem AvramDividend.Classical.avram_a07_remove_cutoff_controlled_jump_kernel {ι : Type*}
    (A : ℕ → ℕ → ℝ) (J : ι → ℝ)
    (F : ℕ → ℕ → ℝ) (G : ι → ℝ)
    (hJ : Summable (fun s => (J s)^2))
    (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hG : ∀ s, |G s| ≤ K*(J s)^2)
    (hEnergy : ∀ᶠ n in atTop, (∑ i ∈ Finset.range n, (A n i)^2) ≤ M)
    (hCut : ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ → ℝ,
        (∀ s, |G s*(1-c (J s))| ≤ ε*(J s)^2) ∧
        (∀ n i, i ∈ Finset.range n →
          |F n i*(1-c (A n i))| ≤ ε*(A n i)^2) ∧
        (∀ s, 0 ≤ c (J s) ∧ c (J s) ≤ 1) ∧
        Tendsto (fun n => ∑ i ∈ Finset.range n, F n i*c (A n i)) atTop
          (nhds (∑' s, G s*c (J s)))) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, F n i) atTop (nhds (∑' s, G s)) := by sorry
