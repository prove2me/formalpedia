-- Prove2me | Theorems.hex_6d.hex_5a.Thm_ThermalMPSChain_theorem_8_1
-- name    : ThermalMPSChain.theorem_8_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:32.967722+00:00
-- url     : https://prove2.me/theorems/6d5a003b-a16e-57d8-8442-c3ccc2729b13
-- title:
--   Theorem 8.1 — entanglement bulk decomposition e^{−βH} = M·e^{−β(H−H₁)}·X
-- statement:
--   For every geometrically $K$-local Hamiltonian $H$ on a chain of $n\ge1$ qubits, every $0<\gamma<1$ and every $0\le\beta<\infty$, with $c_\gamma=K(5+\log(1/\gamma))$ and $m=\lceil\exp(\max\{2\beta,1\}c_\gamma)\rceil$, there are an operator $M$ supported on the first $m$ sites and a quasilocal perturbation of the identity $X$ with decay $\gamma$ (Definition 5.2) such that
--   $$e^{-\beta H}=M\cdot e^{-\beta(H-H_1)}\cdot X.$$
--
--   Differences from the source: none.
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Theorem 8.1, p. 20 (PDF p. 22)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Theorem 8.1 (Entanglement bulk decomposition).** arXiv:2602.13386v2, Theorem 8.1, p. 20.

For every geometrically `K`-local Hamiltonian `H` on a chain of `n ≥ 1` qubits, every
`0 < γ < 1` and every `0 ≤ β < ∞`: with `c_γ = K(5 + log(1/γ))` and
`m = ⌈exp(max{2β, 1} c_γ)⌉`, there are `M` supported on the first `m` sites and a quasilocal
perturbation of the identity `X` with decay `γ` (Definition 5.2) such that
`e^{-βH} = M · e^{-β(H - H₁)} · X`. -/
theorem theorem_8_1 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (γ : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ M X : Op n,
      IsSupportedOn M
          (prefixSet n ⌈Real.exp (max (2 * β) 1 * ((K : ℝ) * (5 + Real.log (1 / γ))))⌉₊) ∧
        IsQuasilocalPerturbation γ X ∧
        expNeg β H.ham = M * expNeg β H.hamRest * X := by sorry

end ThermalMPSChain
