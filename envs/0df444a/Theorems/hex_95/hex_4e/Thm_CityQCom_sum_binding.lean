-- Prove2me | Theorems.hex_95.hex_4e.Thm_CityQCom_sum_binding
-- name    : CityQCom.sum_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T20:20:52.645386+00:00
-- url     : https://prove2.me/theorems/954e8884-8265-5dc6-a1c0-8c6b70eb353c
-- title:
--   Honest binding implies sum binding
-- statement:
--   Let $S=(\psi_0,\psi_1)$ be a canonical quantum bit commitment on $C\otimes R$. A sum-binding attack prepares a unit vector $\phi$ on $C\otimes R\otimes Z$, sends $C$, and to open $b$ applies a unitary $U_b$ to $R\otimes Z$; let $p_b=\|(|\psi_b\rangle\langle\psi_b|\otimes1_Z)(1_C\otimes U_b)\phi\|^2$ be the probability that the opening of $b$ is accepted. The fixed reduction $\mathrm{honestOfSum}$ produces the honest-binding attack with unitary $U_1U_0^\dagger$ and auxiliary state $\tilde\tau/\|\tilde\tau\|$, where $\tilde\tau=(\langle\psi_0|\otimes1_Z)(1_C\otimes U_0)\phi$. Then the attack is valid whenever $p_0\neq0$, and
--   $$p_0+p_1\;\le\;1+3\sqrt{\mathrm{bind}_S(\mathrm{honestOfSum}(S,A))}.$$
--
--   The auxiliary state depends on $S$ and the attack; it plays the role of the quantum advice allowed in Yan's honest binding. The constant $3$ is not optimal.
-- source:
--   Yan, General Properties of Quantum Bit Commitments, ASIACRYPT 2022, https://eprint.iacr.org/2020/1488 (honest binding implies sum binding)

import Mathlib
import Definitions.hex_34.hex_62.Def_CityQCom

namespace CityQCom

open scoped BigOperators Matrix ComplexOrder

/-- **Honest binding ⇒ sum binding** (Yan, ASIACRYPT 2022). For a valid canonical commitment
`S` and every valid sum-binding attack `A`, the fixed reduction `honestOfSum S A` is a valid
honest-binding attack whenever the opening of `0` succeeds with nonzero probability, and
`openProb S A 0 + openProb S A 1 ≤ 1 + 3 √(bindAdv S (honestOfSum S A))`.
The auxiliary state of `honestOfSum S A` depends on `S` and `A` (it is the residual state of
`U₀ϕ` after projecting onto `ψ₀`); it plays the role of the quantum advice allowed in Yan's
honest binding. The constant `3` is not optimal (`2` suffices). -/
theorem sum_binding {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (S : Commitment C R) (hS : S.IsValid) (A : SumAttack C R) (hA : A.IsValid) :
    (openProb S A false ≠ 0 → (honestOfSum S A).IsValid) ∧
      openProb S A false + openProb S A true ≤
        1 + 3 * Real.sqrt (bindAdv S (honestOfSum S A)) := by
  sorry

end CityQCom
