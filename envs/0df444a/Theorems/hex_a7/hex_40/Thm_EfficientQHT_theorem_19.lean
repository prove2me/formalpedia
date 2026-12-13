-- Prove2me | Theorems.hex_a7.hex_40.Thm_EfficientQHT_theorem_19
-- name    : EfficientQHT.theorem_19
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:26:35.42755+00:00
-- url     : https://prove2.me/theorems/a7405308-675d-50bd-8bec-01fc7ee2ce08
-- title:
--   Theorem 19 · Efficient quantum Hermite transform
-- statement:
--   For each $N>0$ and $\varepsilon>0$, one clean circuit works for every normalized superposition of the first $N$ labels. Its Euclidean error from the sampled Hermite combination with zero workspace is at most $\varepsilon$. Include the factor $(-1)^k$ of Eq. (1) relative to the LTF convention. With $u=\max(4,1/\varepsilon)$, the data dimension is at most $C(N+4+u)^7$ and the elementary gate count is at most $C(1+\log N+\log u)^3\log u$. The data dimension excludes clean scratch. Padding extends the stated complexity regime.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §4, Eqs. (1), (37)–(38)

import Mathlib
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
open QAlgorithms QuantumLTF.Example QuantumLTF.Membership

theorem EfficientQHT.theorem_19 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ ε : ℝ, 0 < ε →
      let u := max 4 (1/ε)
      ∃ (q a : ℕ) (U : Circuit gates12 (q+a)),
        0 < q ∧ N ≤ 2^q ∧ (2:ℝ)^q ≤ C*((N:ℝ)+4+u)^7 ∧
        (U.size : ℝ) ≤ C*(1+Real.log N+Real.log u)^3*Real.log u ∧
        ∀ c : Fin N → ℂ, (∑ k, ‖c k‖^2) = 1 →
          ‖act U.unitary (∑ k : Fin N, c k •
                ket (Fin.append (natToBits q k) (fun _ : Fin a => false))) -
              ∑ k : Fin N, (c k * (-1:ℂ)^k.val) • (WithLp.toLp 2 fun z : Qubits (q+a) =>
                if ∀ j : Fin a, z (Fin.natAdd q j) = false then
                  discreteHermiteKet q k (z ∘ Fin.castAddEmb a) else 0)‖ ≤ ε := by sorry
