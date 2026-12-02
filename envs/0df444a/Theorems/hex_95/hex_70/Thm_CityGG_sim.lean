-- Prove2me | Theorems.hex_95.hex_70.Thm_CityGG_sim
-- name    : CityGG.sim
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T12:15:20.927722+00:00
-- url     : https://prove2.me/theorems/95706885-be9d-5c04-85f1-2695a2b23791
-- title:
--   Simulation lemma for generic algorithms
-- statement:
--   Let $\Omega$ be a finite set of secrets, $k\in\mathbb N$, and $\mathrm{ev}:\mathbb Z_p^k\to(\Omega\to\mathbb Z_p)$ an additive map (evaluating a coefficient vector at a secret). Let $\mathrm{init}$ be a nonempty list of coefficient vectors, $T$ an $(m,e)$-bounded generic algorithm, and $\beta\in\mathbb N$ such that every nonzero $c\in\mathbb Z_p^k$ has $|\{\omega:\mathrm{ev}(c)(\omega)=0\}|\le\beta$. Then the number of $\omega$ for which the real run of $T$ on $\mathrm{ev}(\mathrm{init})(\omega)$ differs (in output or in the final registers) from the formal run on $\mathrm{init}$ evaluated at $\omega$ is at most
--   $$\min\!\Big(e,\binom{|\mathrm{init}|+m+1}{2}\Big)\cdot\beta.$$
-- source:
--   V. Shoup, Lower Bounds for Discrete Logarithms and Related Problems, EUROCRYPT 1997, https://doi.org/10.1007/3-540-69053-0_18 (Theorems 1-3: generic DLOG, DH and DDH bounds); model of U. Maurer, Abstract Models of Computation in Cryptography, IMA C&C 2005, https://doi.org/10.1007/11586821_1 (Section 3). Constants are this formalization's.

import Definitions.hex_c5.hex_bc.Def_CityGG

namespace CityGG

/-- **Generic simulation lemma (core).** Run a generic algorithm "formally" on coefficient
vectors `c ∈ (ZMod p)^k`, where equality means equality of vectors, and "really" on the values
`ev c ω` for a secret `ω`, where `ev` is additive. If every nonzero vector `c` has at most `β`
secrets `ω` with `ev c ω = 0`, then the real run (output and registers) differs from the formal
run (mapped through `ev · ω`) for at most `min(e, C(n₀ + m + 1, 2)) · β` secrets, where `n₀` is
the number of initial registers, `m` bounds the group operations and `e` the equality queries. -/
theorem sim (p : ℕ) [Fact p.Prime] {α Ω : Type} [DecidableEq α] [Fintype Ω] {k : ℕ}
    (ev : (Fin k → ZMod p) →+ (Ω → ZMod p)) (init : List (Fin k → ZMod p)) (hinit : init ≠ [])
    (T : GAlg α) (m e : ℕ) (hT : T.Bounded m e) (β : ℕ)
    (hβ : ∀ c : Fin k → ZMod p, c ≠ 0 → (Finset.univ.filter fun ω => ev c ω = 0).card ≤ β) :
    (Finset.univ.filter fun ω =>
      T.run (init.map fun c => ev c ω) ≠
        ((T.run init).1, (T.run init).2.map fun c => ev c ω)).card ≤
      min e ((init.length + m + 1).choose 2) * β := by sorry

end CityGG
