-- Prove2me | Theorems.hex_6d.hex_b7.Thm_FullNonlocality_qubit_activation_sec4
-- name    : FullNonlocality.qubit_activation_sec4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:14.256273+00:00
-- url     : https://prove2.me/theorems/6db7e4a5-9958-5176-b410-6763ccce044b
-- title:
--   Sec. IV qubit activation — $(\sqrt p|00\rangle+\sqrt{1-p}|11\rangle)^{\otimes k}$ is fully nonlocal once $(\sqrt p)^k\le1/2$
-- statement:
--   (a) Let $1/2\le p\le1$ and $k\ge1$. If $(\sqrt p)^k\le1/2$, then the $k$-copy state $(\sqrt p\,|00\rangle+\sqrt{1-p}\,|11\rangle)^{\otimes k}$, with Alice holding all $k$ A-qubits and Bob all $k$ B-qubits, is fully nonlocal. (For $p=1/2$, $k=2$ suffices: $(\sqrt{1/2})^2=1/2$.)
--
--   (b) For every $1/2\le p<1$ there is $k\ge1$ with $(\sqrt p)^k\le1/2$.
--
--   Differences from the source:
--   - reading: "√pk ≤ 1/2" (text layer) → (√p)^k ≤ 1/2; reason: the page image shows √p with exponent k; (√p)^k = √(p^k)
--   - encoding: |ψ⟩^{⊗k} with Alice holding the k A-qubits → the vector on (Fin k → Fin 2) × (Fin k → Fin 2) with entries ∏_t ψ(i_t, j_t); reason: Lean convention; reordering of tensor factors only
--   - reading: "there always exists a value of k such that √p^k ≤ 1/2 for p < 1" with p ≥ 1/2 assumed without loss of generality (Eq. (16)) → (b) for 1/2 ≤ p < 1; reason: the section fixes p ≥ 1/2 before Eq. (16)
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. IV qubit activation (Eqs. (16)-(19)), p. 5

import Mathlib
import Definitions.hex_81.hex_76.Def_FullNonlocality_QuantumBehaviour
import Definitions.hex_f6.hex_58.Def_FullNonlocality_Schmidt

set_option autoImplicit false

namespace FullNonlocality

/-- Sec. IV qubit activation (arXiv:2604.26605v1, Eqs. (16)-(19), p. 5): for
`|ψ⟩ = √p |00⟩ + √(1 − p) |11⟩` with `p ≥ 1/2`, if `(√p)^k ≤ 1/2` then the `k`-copy state
`|ψ⟩^{⊗k}` (Alice holding all `k` A-qubits) is fully nonlocal; and for every `p < 1` such a `k`
exists. -/
theorem qubit_activation_sec4 :
    (∀ (p : ℝ) (k : ℕ), 1 / 2 ≤ p → p ≤ 1 → 1 ≤ k → Real.sqrt p ^ k ≤ 1 / 2 →
      IsFullyNonlocalState (pureState (tensorPowBipartite (qubitState p) k))) ∧
    (∀ p : ℝ, 1 / 2 ≤ p → p < 1 → ∃ k : ℕ, 1 ≤ k ∧ Real.sqrt p ^ k ≤ 1 / 2) := by sorry

end FullNonlocality
