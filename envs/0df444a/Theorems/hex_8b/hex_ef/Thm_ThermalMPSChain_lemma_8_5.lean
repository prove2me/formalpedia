-- Prove2me | Theorems.hex_8b.hex_ef.Thm_ThermalMPSChain_lemma_8_5
-- name    : ThermalMPSChain.lemma_8_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:19.103748+00:00
-- url     : https://prove2.me/theorems/8bef36e6-0b1f-5b26-a570-c1de1ea3a51d
-- title:
--   Lemma 8.5 — nested commutators [H, A_t]_τ keep a shell decomposition with ‖B_{t,τ,ℓ}‖ ≤ a_t 2^τ P_{t+τ,ℓ}
-- statement:
--   Let $H$ be a geometrically $K$-local Hamiltonian on $n\ge1$ qubits and $H_J=\sum_{j\in J}H_j$ the sum of any subfamily $J$ of its terms. Suppose, for a fixed $t\ge1$, $A_t=\sum_{\lambda=1}^nA_{t,\lambda}$ with $\operatorname{supp}(A_{t,\lambda})\subseteq[\lambda]$ and $\|A_{t,\lambda}\|\le a_tP_{t,\lambda}$, where $a_t\ge0$. Then for every integer $\tau\ge0$,
--   $$[H_J,A_t]_\tau=\sum_{\ell=1}^nB_{t,\tau,\ell},\qquad\operatorname{supp}(B_{t,\tau,\ell})\subseteq[\ell],\quad\|B_{t,\tau,\ell}\|\le a_t2^\tau P_{t+\tau,\ell}.$$
--
--   Differences from the source:
--   - generalization: the nested commutator with H → the nested commutator with H_J = Σ_{j∈J} H_j for any subfamily J of the terms; reason: J = all terms is the source's statement; Lemma 8.6 applies the lemma to H − H₁, and the proof only shrinks the continuation sets
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 8.5, p. 22 (PDF p. 24)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 8.5 (Locality of nested commutators).** arXiv:2602.13386v2, Lemma 8.5, p. 22.

Let `H` be a geometrically `K`-local Hamiltonian on `n ≥ 1` qubits and let `H_J = ∑_{j ∈ J} H_j`
be the sum of any subfamily `J` of its terms (`J` = all terms gives `H`; `J` = all terms but
`H₁` gives `H - H₁`). Suppose, for a fixed `t ≥ 1`, `A_t = ∑_{λ=1}^n A_{t,λ}` with
`supp(A_{t,λ}) ⊆ [λ]` and `‖A_{t,λ}‖ ≤ a_t P_{t,λ}`, where `a_t ≥ 0`. Then for every integer
`τ ≥ 0`, `[H_J, A_t]_τ = ∑_{ℓ=1}^n B_{t,τ,ℓ}` with `supp(B_{t,τ,ℓ}) ⊆ [ℓ]` and
`‖B_{t,τ,ℓ}‖ ≤ a_t 2^τ P_{t+τ,ℓ}`. -/
theorem lemma_8_5 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (J : Finset ℕ)
    (hJ : J ⊆ Finset.Icc 1 (n + 1 - K)) (t : ℕ) (ht : 1 ≤ t) (a : ℝ) (ha : 0 ≤ a)
    (A : ℕ → Op n)
    (hA : ∀ lam ∈ Finset.Icc 1 n,
      IsSupportedOn (A lam) (prefixSet n lam) ∧ opNorm (A lam) ≤ a * (growthCount K n t lam : ℝ)) :
    ∀ τ : ℕ, ∃ B : ℕ → Op n,
      nestedComm (∑ j ∈ J, H.term j) (∑ lam ∈ Finset.Icc 1 n, A lam) τ =
          ∑ ℓ ∈ Finset.Icc 1 n, B ℓ ∧
        ∀ ℓ ∈ Finset.Icc 1 n, IsSupportedOn (B ℓ) (prefixSet n ℓ) ∧
          opNorm (B ℓ) ≤ a * 2 ^ τ * (growthCount K n (t + τ) ℓ : ℝ) := by sorry

end ThermalMPSChain
