-- Prove2me | Theorems.hex_be.hex_8d.Thm_CitySieve_dixon_half
-- name    : CitySieve.dixon_half
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T02:31:36.990066+00:00
-- url     : https://prove2.me/theorems/be8dd318-82a2-5756-b72a-ad86d75ca115
-- title:
--   Dixon's randomization lemma: the square splits $n$ with probability at least $1/2$
-- statement:
--   Let $n$ be odd with distinct prime divisors $p\ne q$. Let $A$ be any predicate on vectors of squares, and let $\mathrm{post}$ map a vector of squares to a pair $(S,y)$. Suppose that for every vector of units $x\in((\mathbb Z/n)^\times)^m$ with $A(x_1^2,\dots,x_m^2)$, $S$ is nonempty and $y^2=\prod_{i\in S}x_i^2$. Then the number of $x$ with $A(x^2)$ is at most twice the number of $x$ with $A(x^2)$, $\prod_{i\in S}x_i\ne y$ and $\prod_{i\in S}x_i\ne -y$.
-- source:
--   Buhler–Lenstra–Pomerance, Factoring integers with the number field sieve, LNM 1554 (1993), https://doi.org/10.1007/BFb0091534; Dixon, Math. Comp. 36 (1981), https://doi.org/10.1090/S0025-5718-1981-0595059-1; Pomerance, EUROCRYPT 1984, https://doi.org/10.1007/3-540-39757-4_17; Dixon 1981, Lemma 2 (randomization over the choice of $x_i$)

import Definitions.hex_b8.hex_62.Def_CitySieve

namespace CitySieve

/-- **Dixon's randomization lemma.** Let `n` be odd with two distinct prime factors. Sample
units `x_1, …, x_m` of `ℤ/n` uniformly, keep the sample when an acceptance test `A` on the
squares `x_i²` passes (e.g. "every `x_i² mod n` is smooth"), and let a postprocessing map
`post`, which sees only the squares, choose a nonempty set `S` and a `y` with
`y² = ∏_{i ∈ S} x_i²`. Then among accepted samples, at least half have
`∏_{i ∈ S} x_i ≠ ±y`. (For such a sample `gcd(∏ x_i - y, n)` is a proper factor of `n`;
that step is `GNFS.nontrivial_gcd_of_sq_eq_sq` and is not restated here.) The case `m = 0` is
degenerate: no sample is accepted. -/
theorem dixon_half {n : ℕ} [NeZero n] (hn : Odd n) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) {m : ℕ} (A : (Fin m → ZMod n) → Prop)
    (post : (Fin m → ZMod n) → Finset (Fin m) × ZMod n)
    (hpost : ∀ x : Fin m → (ZMod n)ˣ, A (fun i => (x i : ZMod n) ^ 2) →
      (post fun i => (x i : ZMod n) ^ 2).1.Nonempty ∧
      (post fun i => (x i : ZMod n) ^ 2).2 ^ 2 =
        ∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n) ^ 2) :
    count (fun x : Fin m → (ZMod n)ˣ => A fun i => (x i : ZMod n) ^ 2) ≤
      2 * count (fun x : Fin m → (ZMod n)ˣ => A (fun i => (x i : ZMod n) ^ 2) ∧
        (∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n)) ≠
          (post fun i => (x i : ZMod n) ^ 2).2 ∧
        (∏ i ∈ (post fun i => (x i : ZMod n) ^ 2).1, (x i : ZMod n)) ≠
          -(post fun i => (x i : ZMod n) ^ 2).2) := by sorry

end CitySieve
