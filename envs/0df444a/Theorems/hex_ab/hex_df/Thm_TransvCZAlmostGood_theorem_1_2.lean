-- Prove2me | Theorems.hex_ab.hex_df.Thm_TransvCZAlmostGood_theorem_1_2
-- name    : TransvCZAlmostGood.theorem_1_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:01.98659+00:00
-- url     : https://prove2.me/theorems/abdfc415-b96e-561a-bc87-2490cfb436fc
-- title:
--   Theorem 1.2 — random punctured RS codes are (two-way) product-expanding
-- statement:
--   Fix an integer $t\ge2$ and $\nu_1,\dots,\nu_t\in(0,1)$. There are $c=c(\nu_i,t)>0$ and $n_0$ such that for every $n\ge n_0$, with $m_i=\lfloor\nu_in\rfloor$, and every finite field $\mathbb F_q$ of characteristic $2$ with $q>2^{tn^t}$: if $E_1,\dots,E_t\subseteq\mathbb F_q$ are independent uniformly random $n$-element subsets and $C_i=\mathrm{RS}_q(E_i,m_i)$, then with probability at least $1-2^{tn^t-\log_2q}$
--   $$\rho(C_1^\perp,\dots,C_t^\perp)>c,\tag{1.1}$$
--   and, if all $\nu_i\le\tfrac12$, also
--   $$\rho(C_1^\times,\dots,C_t^\times)>c\quad\text{for every choice }C_i^\times\in\{C_i,C_i^\perp\}.\tag{1.2}$$
--
--   For $\nu_i\le\frac12$ this gives two-way product expansion, $\rho(C_1,\dots,C_t),\rho(C_1^\perp,\dots,C_t^\perp)>c$, which is what makes punctured RS codes usable as local codes of almost-good qLDPC codes and qLTCs.
--
--   Differences from the source:
--   - encoding: ρ(…) > c with c = c(ν_i,t) > 0 existential → IsProductExpanding c with c > 0 existential; reason: ∃c>0 with ρ > c iff ∃c>0 with ρ ≥ c (take c/2), and ρ ≥ c iff c-product-expanding
--   - encoding: probability ≥ 1 − 2^{tn^t − log q} → 1 − 2^{tn^t}/q; reason: log = log_2 and q a power of 2
--   - encoding: "n sufficiently large" → ∃ n₀ ∀ n ≥ n₀, n₀ depending only on t, ν; reason: standard
--   - reading: the punctured RS code of an n-element set E → RS code on the points of E listed in a fixed order; reason: product expansion does not depend on the order of the coordinates
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Theorem 1.2, eqs. (1.1)–(1.2), p. 3

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

namespace TransvCZAlmostGood

open RandProdExp.TwoSided in
/-- Theorem 1.2: random punctured RS codes over a field with `q > 2^{tn^t}` elements are, with
probability at least `1 - 2^{tn^t - log₂ q}`, product-expanding in the dual (eq. (1.1)), and, when all
`ν_i ≤ 1/2`, for every choice of codes and duals (eq. (1.2)), with a constant `c(ν_i, t) > 0`. -/
theorem theorem_1_2 (t : ℕ) (ht : 2 ≤ t) (ν : Fin t → ℝ) (hν : ∀ i, 0 < ν i ∧ ν i < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Type) [Field F] [Fintype F] [CharP F 2],
      2 ^ (t * n ^ t) < Fintype.card F →
      1 - (2 : ℝ) ^ (t * n ^ t) / Fintype.card F ≤
        setProb F t n (fun E =>
          IsProductExpanding c (fun i => GoodQLTC.dualCode (rsOfSet (E i) ⌊ν i * n⌋₊)) ∧
          ((∀ i, ν i ≤ 1 / 2) → ∀ b : Fin t → Bool,
            IsProductExpanding c (fun i => codeOrDual (b i) (rsOfSet (E i) ⌊ν i * n⌋₊)))) := by sorry

end TransvCZAlmostGood
