-- Prove2me | Theorems.hex_50.hex_48.Thm_CityROM_br_cpa
-- name    : CityROM.br_cpa
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:53.574644+00:00
-- url     : https://prove2.me/theorems/5048d953-7fe4-5eea-8132-dc664823e0c7
-- title:
--   §3.1 Theorem (BR93, CPA): $(f(r),G(r)+x)$ is IND-CPA from one-wayness
-- statement:
--   Let $P$ be a trapdoor function family on a finite set $X$ and $M$ a finite abelian group. The scheme encrypts $x\in M$ under public key $k$ as $(f_k(r),\,G(r)+x)$ for uniform $r\in X$, where $G:X\to M$ is a random oracle. In the IND-CPA game the adversary $A$ receives $k$, queries $G$ adaptively (no bound on the number of queries), and asks once for the challenge on $(m_0,m_1)$. For every $P$ and every $A$,
--   $$\mathrm{Adv}^{\mathrm{cpa}}(A)\le 2\,\mathrm{Adv}^{\mathrm{ow}}_P\bigl(\mathsf{cpaRed}(P,A)\bigr),$$
--   where $\mathrm{Adv}^{\mathrm{ow}}_P(I)=\Pr[f_k(I(k,f_k(x)))=f_k(x)]$ for uniform $x$, and the fixed inverter $\mathsf{cpaRed}(P,A)$, on $(k,y)$, runs $A$ once with its own uniform table for $G$ and challenge $(y,c)$ for a uniform $c\in M$, then outputs the first logged $G$-query $r$ with $f_k(r)=y$.
--
--   This is the paper's bound: with $\lambda=\Pr[\text{success}]-\tfrac12$, BR93 show $\lambda\le\Pr[\text{invert}]$, and $\mathrm{Adv}^{\mathrm{cpa}}=2\lambda$.
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   M. Bellare, P. Rogaway, Random oracles are practical: a paradigm for designing efficient protocols, ACM CCS 1993, https://doi.org/10.1145/168588.168596 (author copy https://cseweb.ucsd.edu/~mihir/papers/ro.pdf), §3.1 "Theorem" (unnumbered; polynomial security of $E^G(x)=f(r)\|G(r)\oplus x$), proof in Appendix A

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

/-- **Bellare–Rogaway 1993, IND-CPA scheme `(f(r), G(r) + x)`.** For every trapdoor
function family `P` and every IND-CPA adversary `A` (any number of `G` queries),
`Adv^cpa(A) ≤ 2 · Adv^ow_P(cpaRed P A)`, where the fixed inverter `cpaRed` runs `A` once
with a simulated `G` and a uniform challenge, and outputs a logged `G` query that `f`
maps to its input. -/
theorem br_cpa {X M : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
    [DecidableEq M] (P : TDP X) (A : OAdv P.K (CQ X M) (CA X M) Bool) :
    advCPA P A ≤ 2 * advOW P (cpaRed P A) := by
  sorry

end CityROM
