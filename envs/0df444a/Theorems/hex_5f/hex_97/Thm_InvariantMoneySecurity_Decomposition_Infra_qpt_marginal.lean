-- Prove2me | Theorems.hex_5f.hex_97.Thm_InvariantMoneySecurity_Decomposition_Infra_qpt_marginal
-- name    : InvariantMoneySecurity.Decomposition.Infra.qpt_marginal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:33.828008+00:00
-- url     : https://prove2.me/theorems/5f971792-32df-568d-b242-e1902bbddc54
-- title:
--   Uniform QPT families can discard part of their output
-- statement:
--   Let $A$ be a uniform quantum polynomial-time family of circuits with $i(n)$ input and $2\,o(n)$ output qubits. Then there is a uniform quantum polynomial-time family $B$ with $i(n)$ input and $o(n)$ output qubits such that, for every $n$ and every operator $\rho$ on $i(n)$ qubits,
--   $$B_n(\rho)=\operatorname{Tr}_2 A_n(\rho),$$
--   the partial trace of $A$'s output over its second register of $o(n)$ qubits.
--
--   In the proof of Theorem 6.5 this turns a measure-first forger into a preparation algorithm that keeps a single output register.
--
--   **Formalization Note** Families are `QPT i o` and the partial trace is `firstMarginal`.
-- source:
--   Schmiedel and Yu, Anchoring the Security of Invariant Quantum Money, STOC 2027 submission #164, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/164.pdf, proof of Theorem 6.5 (p. 28): 'the algorithm that runs A(p,|x>) and keeps R_2 is quantum polynomial-time'

import Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
set_option autoImplicit false

namespace InvariantMoneySecurity.Decomposition.Infra
open InvariantMoneySecurity.Decomposition

/-- Uniform QPT families are closed under discarding the second half of the output. -/
theorem qpt_marginal {i o : ℕ → ℕ} (A : QPT i (fun n => o n + o n)) :
    ∃ B : QPT i o, ∀ n (ρ : Matrix (Bits (i n)) (Bits (i n)) ℂ),
      B.run n ρ = firstMarginal (A.run n ρ) := by sorry

end InvariantMoneySecurity.Decomposition.Infra
