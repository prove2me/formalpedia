-- Prove2me | Theorems.hex_af.hex_35.Thm_CityEM_key_dist
-- name    : CityEM.key_dist
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:16:42.09269+00:00
-- url     : https://prove2.me/theorems/af35fcb4-52fe-5de4-9e4f-7ac0a7f79691
-- title:
--   Key-distribution bound for Even–Mansour
-- statement:
--   Let $X$ be a finite abelian group with $N=|X|$, and let $\kappa : K \to X \times X$ be a key schedule on a nonempty finite set $K$. Suppose that for every $a \in X$ both $\Pr_{k}[\kappa(k)_1 = a] \le \delta$ and $\Pr_{k}[\kappa(k)_2 = a] \le \delta$, for $k$ uniform on $K$. Then every deterministic adaptive distinguisher $D$ that makes at most $q_e$ queries to the construction and at most $q_p$ queries to the public permutation (forward or inverse) satisfies $$\mathrm{Adv}_\kappa(D) \le 2\,q_e\,q_p\,\delta.$$ Here $\mathrm{Adv}_\kappa(D)$ is the absolute difference between the probabilities that $D$ outputs true with oracles $(E_{\kappa(k)}, P)$, where $E_{k_1,k_2}(x)=P(x+k_1)+k_2$ and $P$ is a uniform permutation, and with oracles $(\pi, P)$ for independent uniform permutations $\pi, P$.
-- source:
--   Chen–Steinberger, EUROCRYPT 2014 (H-coefficient proof of Even–Mansour), https://eprint.iacr.org/2013/222, Section 4 with r=1

import Definitions.hex_f6.hex_84.Def_CityEM

namespace CityEM

open LubyRackoff

/-- Core bound (H-coefficient). If neither key of the schedule `κ` takes any single value
with probability above `δ`, then an adversary making at most `qe` construction queries and
`qp` public-permutation queries has advantage at most `2·qe·qp·δ`. -/
theorem key_dist {X K : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [Fintype K] [Nonempty K] (κ : K → X × X) (δ : ℝ)
    (hδ : ∀ a : X, prob (fun k : K => (κ k).1 = a) ≤ δ ∧ prob (fun k : K => (κ k).2 = a) ≤ δ)
    (D : Dist (Query X) X) (qe qp : ℕ) (hD : QueryBounded D qe qp) :
    advK κ D ≤ 2 * qe * qp * δ := by
  sorry

end CityEM
