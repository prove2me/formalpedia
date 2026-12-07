-- Prove2me | Theorems.hex_a3.hex_e7.Thm_CityAIROM_ow_compress
-- name    : CityAIROM.ow_compress
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:37.170626+00:00
-- url     : https://prove2.me/theorems/a3e72a9f-0497-5ce0-ab6a-344b7d2b9d61
-- title:
--   Compression bound for inverting a random function with advice
-- statement:
--   Let $H:X\to Y$ be uniformly random, $N=|X|$, $M=|Y|$, let $\mathrm{adv}:(X\to Y)\to[2^S]$ be any advice function and let $A(s,y)$ make at most $T$ queries. Say $A$ inverts $y$ under $H$ if $H(A(\mathrm{adv}(H),y)^H)=y$. If $g(T+1)\le m$, then
--   $$\Pr_H\big[A\text{ inverts at least }m\text{ images }y\in Y\big]\le\frac{2^S\binom{M}{g}\binom{N}{g}}{M^g}.$$
-- source:
--   R. Gennaro, L. Trevisan, Lower bounds on the efficiency of generic cryptographic constructions, FOCS 2000, https://eprint.iacr.org/2000/017; A. De, L. Trevisan, M. Tulsiani, Time space tradeoffs for attacks against one-way functions and PRGs, CRYPTO 2010, https://eccc.weizmann.ac.il/report/2009/113/ (compression arguments for inversion with advice; adapted here to random functions, counting inverted images). Explicit encoding bound is ours.

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **Compression bound for inverting a random function with advice (in the style of
Gennaro–Trevisan and De–Trevisan–Tulsiani).** Let `A` be an inverter that on advice `s` and
image `y` makes at most `T` queries, and let `adv` be any `S`-bit advice function of the
oracle. If `g (T + 1) ≤ m`, then the probability over a uniformly random `H : X → Y` that
`A (adv H)` returns a preimage for at least `m` images `y ∈ Y` is at most
`2^S · C(M, g) · C(N, g) / M^g`, where `N = |X|`, `M = |Y|`. -/
theorem ow_compress {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {S T : ℕ} (A : Fin (2 ^ S) → Y → OComp X Y X) (hA : ∀ s y, (A s y).QueryBounded T)
    (adv : (X → Y) → Fin (2 ^ S)) (m g : ℕ) (hg : g * (T + 1) ≤ m) :
    prob (fun H : X → Y => m ≤ (inverted A (adv H) H).card) ≤
      2 ^ S * ((Fintype.card Y).choose g : ℝ) * ((Fintype.card X).choose g : ℝ) /
        (Fintype.card Y : ℝ) ^ g := by sorry

end CityAIROM
