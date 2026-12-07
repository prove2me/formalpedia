-- Prove2me | Theorems.hex_a9.hex_b2.Thm_CityAIROM_ow_bf
-- name    : CityAIROM.ow_bf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:36.931116+00:00
-- url     : https://prove2.me/theorems/a9b2332a-9ea9-571d-8bb6-429519337f8d
-- title:
--   One-wayness of a random oracle in the bit-fixing model
-- statement:
--   Let $f$ be a partial assignment on $X$ fixing at most $P$ points and let $B(y)$ be an inverter making at most $T$ queries for each $y$ (it may depend on $f$). In the one-wayness game, $x\in X$ is uniform, the challenger queries $y=H(x)$, the inverter outputs $x'=B(y)^H$, and the verifier accepts iff $H(x')=y$. When $H$ is uniform among the functions consistent with $f$,
--   $$\Pr\big[\text{accept}\big]\le\frac{P+T+1}{N}+\frac{P+T+1}{M},\qquad N=|X|,\ M=|Y|.$$
-- source:
--   S. Coretti, Y. Dodis, S. Guo, J. Steinberger, Random oracles and non-uniformity, EUROCRYPT 2018, https://eprint.iacr.org/2017/937 (one-way functions in the BF-ROM, bound $O((P+T)/N+(P+T)/M)$; explicit constants are ours).

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **One-wayness in the bit-fixing random-oracle model (CDGS18).** For every partial
assignment `f` fixing at most `P` points and every online inverter `B` making at most `T`
queries (which may depend arbitrarily on `f`), the one-wayness game with a uniform challenge
point `x` is won with probability at most `(P + T + 1)/N + (P + T + 1)/M` when `H` is uniform
among the functions consistent with `f`, where `N = |X|` and `M = |Y|`. -/
theorem ow_bf {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {T P : ℕ} (B : Y → OComp X Y X) (hB : ∀ y, (B y).QueryBounded T)
    (f : X → Option Y) (hf : fixedCard f ≤ P) :
    probBF f (fun H x => (owGame B x).eval H = true) ≤
      ((P + T + 1 : ℕ) : ℝ) / (Fintype.card X : ℝ) +
        ((P + T + 1 : ℕ) : ℝ) / (Fintype.card Y : ℝ) := by sorry

end CityAIROM
