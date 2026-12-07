-- Prove2me | Theorems.hex_85.hex_0c.Thm_CityRSA_fdh
-- name    : CityRSA.fdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:48.350832+00:00
-- url     : https://prove2.me/theorems/850c2906-90b7-5c09-896a-fb6a163e6e0e
-- title:
--   RSA full-domain hash is EUF-CMA secure in the random-oracle model (Coron bound)
-- statement:
--   Fix an RSA key with modulus $n$, a finite message space $M$, and a signing budget $q_S$. The random oracle is a uniform function $H\colon M\to(\mathbb Z/n)^\times$, a signature on $m$ is $H(m)^d$, and a forger $F$ makes adaptive hash and signing queries (any number of hash queries, at most $q_S$ answered signing queries) and wins if it outputs $(m^*,\sigma^*)$ with $\sigma^{*e}=H(m^*)$ and $m^*$ never signed. Then
--   $$\mathrm{Adv}^{\mathrm{euf\text{-}cma}}_{\mathrm{FDH}}(F)\ \le\ e\cdot(q_S+1)\cdot \mathrm{Adv}^{\mathrm{rsa}}\bigl(\mathrm{coronRed}(q_S+1,q_S,F)\bigr),$$
--   where Coron's fixed reduction embeds its challenge $y$ as $H(m)=y\,r(m)^e$ with probability $1/(q_S+1)$ independently per message and sets $H(m)=r(m)^e$ otherwise.
-- source:
--   J.-S. Coron, On the Exact Security of Full Domain Hash, CRYPTO 2000, Theorem 1; Bellare-Rogaway, CCS 1993

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **RSA full-domain hash is EUF-CMA in the random-oracle model (Coron 2000).** For every
key, finite message space `M`, signing budget `qS` and forger `F`, the forgery probability of
`F` is at most `exp(1) * (qS + 1)` times the RSA advantage of the fixed reduction
`coronRed (qS + 1) qS F`. -/
theorem fdh (k : Key) {M : Type} [Fintype M] [DecidableEq M] (qS : ℕ) (F : Forger k.n M) :
    advFDH k qS F ≤ Real.exp 1 * (qS + 1) * advRSA k (coronRed (qS + 1) qS F) := by sorry

end CityRSA
