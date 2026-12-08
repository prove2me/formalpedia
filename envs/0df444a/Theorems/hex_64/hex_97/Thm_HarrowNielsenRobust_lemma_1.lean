-- Prove2me | Theorems.hex_64.hex_97.Thm_HarrowNielsenRobust_lemma_1
-- name    : HarrowNielsenRobust.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:19.670477+00:00
-- url     : https://prove2.me/theorems/64973599-da31-51cc-ae11-df5f38ce0299
-- title:
--   Lemma 1 — one simulated gate step costs at most $c2^{-l}$ in trace distance
-- statement:
--   Let $\mathcal E$ be a separable two-qubit gate acting on qubits $a\ne b$ of $q$ qubits, and let a gate simulation procedure, with transition probabilities $p(\vec s'|\vec s)$, simulate $\mathcal E$ (Eq. (20): on every valid input it outputs valid configurations that agree with the input off $\{a,b\}$, and the represented two-qubit state is within $c2^{-l}$ of $\mathcal E(\rho(\vec s_a)\otimes\rho(\vec s_b))$). If a valid $\vec s$ is input with probability $p(\vec s)$ and $p(\vec s')$ is the output distribution, then with $\sigma=\sum_{\vec s}p(\vec s)\rho(\vec s)$ and $\sigma'=\sum_{\vec s'}p(\vec s')\rho(\vec s')$ (Eqs. (24)-(25)),
--   $$D(\mathcal E(\sigma),\sigma')\le c2^{-l}.\qquad(26)$$
--
--   Differences from the source:
--   - generalization: "the gate simulation procedure" (≤ 16 outputs with l-bit probabilities, found by search) → any transition kernel K meeting the Eq. (20) guarantee on every valid input (SimulatesGate); reason: the proof uses only Eq. (20) and that the other qubits are unchanged; the paper's procedure is such a kernel
--   - encoding: a two-qubit gate E acting on qubits A, B of the computer → embedGate a b E with a ≠ b on Fin q → Fin 2; reason: E ⊗ I on the remaining qubits
-- source:
--   arXiv:quant-ph/0301108v1, Lemma 1, p. 6

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_a6.hex_a4.Def_HarrowNielsenRobust_Simulation

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Lemma 1, arXiv:quant-ph/0301108v1, p. 6. Suppose a valid configuration `s` is input to a gate
simulation procedure (a transition kernel `K`) for the gate `E` on qubits `a ≠ b` with probability
`p(s)`, and `p(s')` is the output distribution. With `σ = ∑_s p(s) ρ(s)` and
`σ' = ∑_{s'} p(s') ρ(s')`, if the procedure simulates `E` (Eq. (20)), then `D(E(σ), σ') ≤ c 2^{-l}`. -/
theorem lemma_1 {q : ℕ} (c : ℝ) (l : ℕ) (a b : Fin q) (hab : a ≠ b)
    (E : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hE : IsChannel E) (hEs : IsSeparableOp E)
    (K : Config q → Config q →₀ ℝ) (hK : SimulatesGate c l a b E K)
    (p : Config q →₀ ℝ) (hp : IsDist p) (hpv : ∀ s ∈ p.support, ValidConfig l s) :
    traceDist (embedGate a b E (mixConfig p)) (mixConfig (pushDist K p)) ≤ c * 2 ^ (-(l : ℤ)) := by sorry

end HarrowNielsenRobust
