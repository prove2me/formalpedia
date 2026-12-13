-- Prove2me | Theorems.hex_4b.hex_ca.Thm_EfficientQHT_theorem_1
-- name    : EfficientQHT.theorem_1
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:26:24.622698+00:00
-- url     : https://prove2.me/theorems/4bca3f8e-f9da-55b2-9be0-18cbd6ff9cf1
-- title:
--   Theorem 1 · Exponential fast-forwarding of the discrete oscillator
-- statement:
--   For all sufficiently large $N$, choose a dyadic dimension $M=\Theta(N\log N)$ and an ordered eigenbasis of the discrete oscillator, both independent of time. For every $|t|\le\pi$, a circuit of $O(\log^2 N)$ gates approximates the evolution on every unit vector in the first $N$ levels with vector error $O(e^{-N/10})$. This is the eigenvector formulation. No gap assumption or identification of sampled vectors with eigenvectors is built in.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §3, Theorem 1

import Mathlib
import Definitions.hex_13.hex_67.Def_EfficientQHT_Oscillator
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership EfficientQHT

theorem EfficientQHT.theorem_1 :
    ∃ (b C : ℝ) (N₀ : ℕ), 0 < b ∧ 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ (q : ℕ) (h : N ≤ 2^q) (B : Matrix (Qubits q) (Fin (2^q)) ℂ),
        0 < q ∧ b*N*Real.log N ≤ (2:ℝ)^q ∧ (2:ℝ)^q ≤ C*N*Real.log N ∧
        orderedBasis B ∧ ∀ t : ℝ, |t| ≤ Real.pi →
          ∃ U : Circuit gates12 q, (U.size:ℝ) ≤ C*(Real.log N)^2 ∧
            ∀ c : Fin N → ℂ, (∑ i, ‖c i‖^2) = 1 →
              ‖act U.unitary (lowState B h c) - act (evolve q t) (lowState B h c)‖ ≤
                C * Real.exp (-(N:ℝ)/10) := by sorry
