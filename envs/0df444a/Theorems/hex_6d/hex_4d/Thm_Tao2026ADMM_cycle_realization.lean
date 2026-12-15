-- Prove2me | Theorems.hex_6d.hex_4d.Thm_Tao2026ADMM_cycle_realization
-- name    : Tao2026ADMM.cycle_realization
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:27:34.000195+00:00
-- url     : https://prove2.me/theorems/6d4de10f-731b-50ef-9357-80ffe171c20e
-- title:
--   Proposition 3.2: realization of a prescribed cycle
-- statement:
--   If gamma > 0 and the cycle vectors (3.4) satisfy (3.5), then with theta1, theta2 from (3.6) and beta = 1, an ADMM orbit started at y0 = y_N, z0 = z_1 exists, and every such orbit satisfies x(k+1) = x_i, y(k) = y_{i-1}, z(k) = z_i for i = k mod N.
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Proposition 3.2 (prop:cycle)

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib

namespace Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem cycle_realization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] {γ : ℝ} (hγ : 0 < γ) (y z : Fin N → E)
    (h1 : ∀ i j, i ≠ j → 0 < ⟪cycleP γ y z i, cycleX γ y z i - cycleX γ y z j⟫)
    (h2 : ∀ i j, i ≠ j → 0 < ⟪cycleQ γ y z i, y i - y j⟫)
    (h3 : ∀ i, 0 < ⟪cycleP γ y z i, cycleX γ y z i⟫)
    (h4 : ∀ i, 0 < ⟪cycleQ γ y z i, y i⟫) :
    (∃ xs ys zs : ℕ → E, IsADMMOrbit (maxAffine (cycleX γ y z) (cycleP γ y z))
        (maxAffine y (cycleQ γ y z)) 1 γ xs ys zs ∧ ys 0 = y (-1) ∧ zs 0 = z 0) ∧
    ∀ xs ys zs : ℕ → E, IsADMMOrbit (maxAffine (cycleX γ y z) (cycleP γ y z))
        (maxAffine y (cycleQ γ y z)) 1 γ xs ys zs → ys 0 = y (-1) → zs 0 = z 0 →
      ∀ k : ℕ, xs (k + 1) = cycleX γ y z (Fin.ofNat N k) ∧ ys k = y ((Fin.ofNat N k) - 1) ∧
        zs k = z (Fin.ofNat N k) := by
  sorry

end Tao2026ADMM
