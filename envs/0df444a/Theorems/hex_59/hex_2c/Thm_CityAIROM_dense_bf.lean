-- Prove2me | Theorems.hex_59.hex_2c.Thm_CityAIROM_dense_bf
-- name    : CityAIROM.dense_bf
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:36.964797+00:00
-- url     : https://prove2.me/theorems/592cbd61-b7ff-5879-b2a8-f34763bbcc40
-- title:
--   Dense sources versus bit-fixing sources
-- statement:
--   Let $X,Y,\Omega$ be finite, $M=|Y|$, $f$ a partial assignment on $X$, and $B$ a nonempty set of functions $X\to Y$ all consistent with $f$. Suppose that, for every set $J$ of at most $T$ points not fixed by $f$ and every $w:X\to Y$,
--   $$\Pr_{H\gets B}\big[H|_J=w|_J\big]\le c\,M^{-|J|}.$$
--   Then for every family of Boolean query trees $G(\omega)$ making at most $T$ queries,
--   $$\Pr_{H\gets B,\ \omega}\big[G(\omega)^H=1\big]\le c\cdot\Pr_{H\sim f,\ \omega}\big[G(\omega)^H=1\big],$$
--   where on the right $H$ is uniform among the functions consistent with $f$.
-- source:
--   S. Coretti, Y. Dodis, S. Guo, J. Steinberger, Random oracles and non-uniformity, EUROCRYPT 2018, https://eprint.iacr.org/2017/937 (the dense-source to bit-fixing step of the multiplicative presampling proof).

import Mathlib
import Definitions.hex_c9.hex_5e.Def_CityAIROM

namespace CityAIROM

/-- **Dense sources versus bit-fixing (CDGS18, multiplicative step of the presampling
theorem).** Let `B` be a nonempty set of oracles that all agree with the partial assignment
`f`, and suppose `H` uniform on `B` is `c`-dense on the unfixed points for sets of at most
`T` points: for every set `J` of at most `T` points not fixed by `f` and every assignment `w`,
`Pr_{H ∈ B}[H = w on J] ≤ c · M^{-|J|}` with `M = |Y|`. Then every game with game coins `ω`
whose query tree makes at most `T` queries is won with probability at most `c` times its
winning probability in the bit-fixing model with fixed points `f`. -/
theorem dense_bf {X Y Ω : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Ω] {T : ℕ} (G : Ω → OComp X Y Bool) (hG : ∀ ω, (G ω).QueryBounded T)
    (f : X → Option Y) (B : Finset (X → Y)) (hBne : B.Nonempty)
    (hB : ∀ H ∈ B, Consistent f H) (c : ℝ)
    (hc : ∀ J : Finset X, (∀ x ∈ J, f x = none) → J.card ≤ T → ∀ w : X → Y,
      ((B.filter fun H => ∀ x ∈ J, H x = w x).card : ℝ) * (Fintype.card Y : ℝ) ^ J.card ≤
        c * (B.card : ℝ)) :
    probOn B (fun H ω => (G ω).eval H = true) ≤
      c * probBF f (fun H ω => (G ω).eval H = true) := by sorry

end CityAIROM
