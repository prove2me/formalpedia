-- Prove2me | Theorems.hex_cb.hex_70.Thm_CityLWEForms_round_uniform
-- name    : CityLWEForms.round_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:47.200359+00:00
-- url     : https://prove2.me/theorems/cb70f9a6-9224-5382-90d5-5c85ca54d547
-- title:
--   Rounding a uniform element of $\mathbb{Z}_q$ to $\mathbb{Z}_p$ is uniform when $p\mid q$
-- statement:
--   Let $q\ge1$ and $p\mid q$. The rounding map $\lfloor\cdot\rfloor_p:\mathbb Z_q\to\mathbb Z_p$ sends $x$, with representative in $[0,q)$, to $\lfloor x/(q/p)\rfloor \bmod p$. For every $y\in\mathbb Z_p$ and $u$ uniform over $\mathbb Z_q$,
--
--   $$
--   \Pr_u\bigl[\lfloor u\rfloor_p=y\bigr]=\frac1p.
--   $$
--
--   This identifies the ideal world of learning with rounding, $(A,\lfloor u\rfloor_p)$, with the uniform distribution on $\mathbb Z_q^{m\times n}\times\mathbb Z_p^m$.
--
--   **Formalization Note** Rounding is floor rounding on `ZMod.val`.
-- source:
--   Elementary; cf. A. Banerjee, C. Peikert, A. Rosen, Pseudorandom functions and lattices, EUROCRYPT 2012, https://eprint.iacr.org/2011/401 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- For `p ∣ q`, the rounding of a uniform element of `Z_q` is uniform over `Z_p`. -/
theorem round_uniform {q p : ℕ} [NeZero q] (hp : p ∣ q) (y : ZMod p) :
    prob (fun u : ZMod q => rnd p u = y) = 1 / (p : ℝ) := by sorry

end CityLWEForms
