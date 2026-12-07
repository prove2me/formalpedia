-- Prove2me | Theorems.hex_9a.hex_51.Thm_CitySE_prf_mac
-- name    : CitySE.prf_mac
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-06T17:06:11.427474+00:00
-- url     : https://prove2.me/theorems/9a511648-d85a-5725-a35d-dae0d842cc5f
-- title:
--   A pseudorandom function is a strongly unforgeable MAC
-- statement:
--   For every function family $F:D\to R$ (finite $D$, $R$) and every SUF-CMA forger $A$ against the MAC $\mathrm{tag}_k(m)=F_k(m)$,
--   $$\mathrm{Adv}^{\mathrm{suf}}_{\mathrm{prfMac}(F)}(A)\le \mathrm{Adv}^{\mathrm{prf}}_F(\mathrm{macRed}(A))+\frac{1}{|R|}.$$
--   The forger has unlimited tagging queries and one forgery attempt; it wins if its pair $(m,t)$ verifies and is not in its tagging transcript. `macRed` forwards the tagging queries to its oracle and, for a fresh forgery, queries $m$ once more and outputs $1$ iff the answer is $t$.
-- source:
--   Bellare, Kilian, Rogaway, The Security of the Cipher Block Chaining Message Authentication Code, CRYPTO 1994 / JCSS 2000, https://cseweb.ucsd.edu/~mihir/papers/cbc.html (a PRF is a secure MAC); also Goldreich, Goldwasser, Micali 1986

import Definitions.hex_dc.hex_5e.Def_CitySE

namespace CitySE

open CityEtM

/-- **A PRF is a strongly unforgeable MAC.** For every function family `F : D → R` and every
SUF-CMA forger `A` against `prfMac F`,
`advSUF(prfMac F, A) ≤ advPRF(F, macRed A) + 1/|R|`. -/
theorem prf_mac {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (F : PRF D R) (A : OAdv D R (Option (D × R))) :
    advSUF (prfMac F) A ≤ advPRF F (macRed A) + 1 / (Fintype.card R : ℝ) := by sorry

end CitySE
