-- Prove2me | Theorems.hex_50.hex_ea.Thm_CityGT_compress
-- name    : CityGT.compress
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:55.392372+00:00
-- url     : https://prove2.me/theorems/50ead09f-3ec1-5dc4-aaea-96b482e91414
-- title:
--   Compression bound for inverting permutations with advice
-- statement:
--   Let $X$ be a finite set with $N=|X|$, and let $A$ be an inverter with $a$ bits of advice in which every $A(s,y)$ makes at most $q$ queries. Let $\mathrm{adv}$ be any function from permutations of $X$ to $[2^a]$. If $m,g\in\mathbb N$ satisfy $g(q+1)\le m$, then
--   $$\Pr_\pi\big[\,m\le|\mathrm{Inv}_A(\mathrm{adv}(\pi),\pi)|\,\big]\le\frac{2^a\binom{N}{g}}{g!}.$$
-- source:
--   R. Gennaro, L. Trevisan, Lower Bounds on the Efficiency of Generic Cryptographic Constructions, FOCS 2000, https://eprint.iacr.org/2000/017 (random permutations are one-way against non-uniform oracle circuits of size 2^{n/5}, by compression); journal version with Y. Gertner, J. Katz, SIAM J. Comput. 35(1), 2005, https://doi.org/10.1137/S0097539704443276.

import Definitions.hex_87.hex_17.Def_CityGT

namespace CityGT

/-- **Compression bound (Gennaro–Trevisan).** Let `A` be an inverter with `a` bits of advice
making at most `q` queries, and let the advice `adv π` be any function of the permutation.
If `g (q + 1) ≤ m`, then the probability over a uniform permutation `π` of `X` (with `N = |X|`)
that `A` inverts at least `m` points is at most `2^a · C(N, g) / g!`. -/
theorem compress {X : Type} [Fintype X] [DecidableEq X] {a q : ℕ} (A : Inverter X a)
    (hA : ∀ s y, (A s y).QueryBounded q) (adv : Equiv.Perm X → Fin (2 ^ a)) (m g : ℕ)
    (hg : g * (q + 1) ≤ m) :
    probPerm (fun π => m ≤ (inverted A (adv π) π).card) ≤
      2 ^ a * ((Fintype.card X).choose g : ℝ) / (g.factorial : ℝ) := by sorry

end CityGT
