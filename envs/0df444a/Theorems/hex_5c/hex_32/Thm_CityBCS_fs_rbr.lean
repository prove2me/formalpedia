-- Prove2me | Theorems.hex_5c.hex_32.Thm_CityBCS_fs_rbr
-- name    : CityBCS.fs_rbr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:31:39.240273+00:00
-- url     : https://prove2.me/theorems/5c320c52-793b-5a24-893b-1e169cd10df4
-- title:
--   Fiat–Shamir is sound for round-by-round sound protocols
-- statement:
--   Let $P$ be a $k$-round public-coin interactive proof (prover messages in $M$, challenges in $Ch$, final message, verifier $V$) that is round-by-round sound with error $\varepsilon\ge0$, witnessed by a state function $\mathrm{doom}$: the empty transcript is doomed for $x\notin L$; from a doomed partial transcript and any prover message, a uniform challenge leads to a non-doomed transcript with probability at most $\varepsilon$; a doomed full transcript is rejected. In the Fiat–Shamir argument the challenge of round $i$ is $c_i=H(i,x,\tau_{<i},m_i)$ for a uniformly random $H$. Every prover making at most $q$ queries to $H$ outputs $x\notin L$ with an accepting Fiat–Shamir transcript with probability at most $(q+k)\,\varepsilon$.
-- source:
--   R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs, Fiat–Shamir: from practice to theory, STOC 2019, https://eprint.iacr.org/2018/1004 (Fiat–Shamir for round-by-round sound protocols); A. Chiesa, E. Yogev, Building Cryptographic Proofs from Hash Functions, 2024, https://snargsbook.org

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

namespace CityBCS

/-- **Fiat–Shamir for round-by-round sound protocols.** If a `k`-round public-coin
interactive proof is round-by-round sound with error `ε` (witnessed by any state function
`doom`), then every prover making at most `q` queries to a uniform `H` breaks the
Fiat–Shamir argument with probability at most `(q + k)·ε` (`k` counts the verifier's
hash evaluations). -/
theorem fs_rbr {X M Ch : Type} [Fintype X] [Fintype M] [Fintype Ch] [DecidableEq X]
    [DecidableEq M] [DecidableEq Ch] {k : ℕ} (P : PCIP X k M Ch)
    (doom : X → (n : ℕ) → (Fin n → M × Ch) → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hP : P.RBRSound doom ε) (q : ℕ)
    (A : OAdv Unit (FSQ X M Ch k) Ch (X × (Fin k → M × Ch) × M)) (hA : A.Bounded q) :
    advFS P A ≤ ((q : ℝ) + k) * ε := by
  sorry

end CityBCS
