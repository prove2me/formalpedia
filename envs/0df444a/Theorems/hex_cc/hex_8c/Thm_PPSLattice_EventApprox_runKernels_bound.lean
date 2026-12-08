-- Prove2me | Theorems.hex_cc.hex_8c.Thm_PPSLattice_EventApprox_runKernels_bound
-- name    : PPSLattice.EventApprox.runKernels_bound
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:28:20.28399+00:00
-- url     : https://prove2.me/theorems/cc8ccd80-d70a-5076-99b6-bb38c7521a64
-- title:
--   Additive event errors for adaptive finite experiments
-- statement:
--   Starting from two state distributions with error δ, suppose that for every state the two transition kernels at step i have additive event error at most εᵢ. Then the distributions of the full final state after n steps have additive event error at most δ + Σᵢ₌₀ⁿ⁻¹ εᵢ. The kernels may depend on the entire current state.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, §3 (statistical closeness and computational indistinguishability), §3.1 and Assumption 3.4, and §4.4 (hybrid arguments). These are general lemmas underlying the finite-coin implementation.

import Mathlib
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec

open PPSLattice
open scoped ENNReal BigOperators

theorem PPSLattice.EventApprox.runKernels_bound {α : Type} {p q : PMF α} (f g : ℕ → α → PMF α)
    (ε : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) (h₀ : EventApprox p q δ)
    (h : ∀ n x, EventApprox (f n x) (g n x) (ε n)) (n : ℕ) :
    EventApprox (runKernels p f n) (runKernels q g n)
      (δ + ∑ i ∈ Finset.range n, ε i) := by sorry
