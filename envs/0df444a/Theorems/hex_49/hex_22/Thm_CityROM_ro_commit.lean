-- Prove2me | Theorems.hex_49.hex_22.Thm_CityROM_ro_commit
-- name    : CityROM.ro_commit
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:52.74216+00:00
-- url     : https://prove2.me/theorems/4922b8b4-1b95-52e8-b55a-c2d6615d11cf
-- title:
--   The random-oracle commitment $H(m,r)$ is hiding and binding
-- statement:
--   Let $H:M\times R_n\to C$ be a uniformly random function on finite sets and $\mathrm{Com}(m;r)=H(m,r)$.
--   1. **Hiding.** For all $m_0,m_1\in M$ and every adversary $\mathcal A$ making at most $q$ queries, given $H(m_b,r)$ for uniform $r\in R_n$,
--   $$\bigl|\Pr[\mathcal A\to1\mid b=0]-\Pr[\mathcal A\to1\mid b=1]\bigr|\le\frac{2q}{|R_n|}.$$
--   2. **Binding.** Every adversary $\mathcal B$ making at most $q$ queries outputs two openings $(m,r),(m',r')$ with $m\neq m'$ and $H(m,r)=H(m',r')$ with probability at most $\dfrac{(q+2)(q+1)}{2|C|}$.
--
--   The messages in the hiding game are fixed in advance rather than chosen by the adversary.
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   D. Boneh, V. Shoup, A Graduate Course in Applied Cryptography, https://toc.cryptobook.us/ (commitments from a random oracle; folklore)

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **The random-oracle commitment `Com(m; r) = H(m, r)`.** Hiding: for all messages
`m₀, m₁`, every `q`-query adversary has hiding advantage at most `2q / |Rn|`. Binding:
every `q`-query adversary opens a commitment to two different messages with probability at
most `(q + 2)(q + 1) / (2 |C|)`. -/
theorem ro_commit {M Rn C : Type} [Fintype M] [Fintype Rn] [Fintype C] [DecidableEq M]
    [DecidableEq Rn] [DecidableEq C] (q : ℕ) (m₀ m₁ : M)
    (A : OAdv C (M × Rn) C Bool) (hA : A.Bounded q)
    (B : OAdv Unit (M × Rn) C ((M × Rn) × (M × Rn))) (hB : B.Bounded q) :
    advHide m₀ m₁ A ≤ 2 * (q : ℝ) / Fintype.card Rn ∧
      advBind B ≤ ((q + 2) * (q + 1) / 2 : ℝ) / Fintype.card C := by
  sorry

end CityROM
