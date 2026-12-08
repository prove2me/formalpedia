-- Prove2me | Theorems.hex_54.hex_1c.Thm_ProductStateApprox_corollary_22
-- name    : ProductStateApprox.corollary_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:31.465697+00:00
-- url     : https://prove2.me/theorems/541ccc75-7ea3-50c0-833d-5820dbedf645
-- title:
--   Corollary 22 (Derandomized Block Self-Decoupling) — sites $c^i_j\in V_i$ with $\mathbb E_i\mathbb E_{a}I(X_i:Y_a|Y_{c^{B(a)}},Z)\le\frac1k\mathbb E_{i\ne j}I(X_i:X_j|Z)$
-- statement:
--   Let $[n]$ be partitioned into $n/m\ge2$ blocks $V_i$ of size $m$, $B(a)$ the block containing $a$, let $Y_1,\dots,Y_n,Z$ be jointly distributed finite-valued random variables and $X_i=(Y_a)_{a\in V_i}$. For every $0<k<m$ there are $k'<k$ and sites $C=\{c^i_j\}_{i\in[n/m],j\in[k']}$ with $c^i_j\in V_i$ (distinct for each $i$) such that
--   $$\mathop{\mathbb E}_{i\in[n/m]}\ \mathop{\mathbb E}_{a\notin(V_i\cup C)}I\big(X_i:Y_a\big|Y_{c^{B(a)}_1},\dots,Y_{c^{B(a)}_{k'}},Z\big)\le\frac1k\mathop{\mathbb E}_{i\ne j}I(X_i:X_j|Z),$$
--   all expectations uniform.
--
--   Differences from the source:
--   - reading: 'defined as in the above paragraph' (Eq. (42), general ν) → the uniform setting printed in (43): uniform expectations over blocks, over sites a ∉ V_i ∪ C and over ordered pairs of distinct blocks; reason: the expectations in (43) carry no distribution, and the proof applies Lemma 21 with ν uniform and σ uniform over blocks
--   - reading: 'for any k < m', 'E_{i≠j}' → 0 < k < m and n/m ≥ 2; the c^i_1, …, c^i_{k′} are distinct (an embedding into V_i); reason: k = 0 leaves no k′ < k; E_{i≠j} needs two blocks; the sites are chosen from V_i as in Lemma 21
--   - encoding: Y1, …, Yn, Z and the partition V_1, …, V_{n/m} → coordinates inl a, inr () of a joint pmf on Fin n ⊕ Unit; a block map B : Fin n → Fin (n/m) with fibres of size m; reason: the same data
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Corollary 22, p. 21

import Mathlib
import Definitions.hex_d6.hex_7a.Def_ProductStateApprox_Classical
import Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Corollary 22 (Derandomized Block Self-Decoupling), Eq. (43), p. 21: let `[n]` be partitioned
into `n/m ≥ 2` blocks `V_i = B⁻¹(i)` of size `m`, let `Y_1, …, Y_n, Z` be jointly distributed
finite-valued random variables (coordinates `inl a`, `inr ()` of `p`) and `X_i = (Y_a)_{a∈V_i}`.
For every `0 < k < m` there are `k' < k` and sites `c^i_1, …, c^i_{k'}` in `V_i` (distinct) for
every block `i`, with `C` the set of all of them, such that
`E_{i∈[n/m]} E_{a∉(V_i∪C)} I(X_i : Y_a | Y_{c^{B(a)}_1}, …, Y_{c^{B(a)}_{k'}}, Z) ≤ (1/k) E_{i≠j} I(X_i : X_j | Z)`,
all expectations uniform. -/
theorem corollary_22 {n m : ℕ} (hm : 0 < m) (hmn : m ∣ n) (h2 : 2 ≤ n / m)
    (B : Fin n → Fin (n / m)) (hB : IsBlockPartition B m)
    {α : Fin n ⊕ Unit → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (p : (∀ v, α v) → ℝ) (hp : IsPMF p) (k : ℕ) (hk : 0 < k) (hkm : k < m) :
    ∃ k' : ℕ, k' < k ∧ ∃ c : Fin (n / m) → (Fin k' ↪ Fin n), (∀ i l, B (c i l) = i) ∧
      (1 / ((n / m : ℕ) : ℝ)) * ∑ i : Fin (n / m),
          (∑ a : Fin n,
              if B a ≠ i ∧ a ∉ Finset.univ.biUnion (fun i' => Finset.univ.map (c i')) then
                cCMI p (ySet' (block B i)) (ySet' {a}) (ySet' (Finset.univ.map (c (B a))) ∪ zSet')
              else 0) /
            ((Finset.univ.filter fun a : Fin n =>
                B a ≠ i ∧ a ∉ Finset.univ.biUnion (fun i' => Finset.univ.map (c i'))).card : ℝ)
        ≤ (1 / (k : ℝ)) *
          ((∑ i : Fin (n / m), ∑ j : Fin (n / m),
              if i ≠ j then cCMI p (ySet' (block B i)) (ySet' (block B j)) zSet' else 0) /
            (((n / m : ℕ) : ℝ) * (((n / m : ℕ) : ℝ) - 1))) := by sorry

end ProductStateApprox
