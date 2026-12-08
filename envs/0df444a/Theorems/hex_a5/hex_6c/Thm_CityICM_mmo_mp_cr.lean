-- Prove2me | Theorems.hex_a5.hex_6c.Thm_CityICM_mmo_mp_cr
-- name    : CityICM.mmo_mp_cr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:08.85883+00:00
-- url     : https://prove2.me/theorems/a56cf61f-9a19-5c07-8b44-d035ad455ea3
-- title:
--   Matyas–Meyer–Oseas and Miyaguchi–Preneel are collision resistant in the ideal-cipher model
-- statement:
--   Let $K=B$, $\mathrm{mmo}^E(h,m)=E_h(m)+m$ and $\mathrm{mp}^E(h,m)=E_h(m)+m+h$. For $f\in\{\mathrm{mmo},\mathrm{mp}\}$, every initial value $h_0$ and every adversary making at most $q$ forward or inverse queries to a uniformly random cipher $E$ and outputting $(p,p')$,
--   $$\Pr_E\big[(p\ne p'\wedge f^E(p)=f^E(p'))\ \vee\ f^E(p)=h_0\big]\le\frac{(q+2)(q+3)}{|B|}.$$
-- source:
--   J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066 (collision resistance of the group-1 compression functions; cited by content, internal numbering not checked)

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Collision resistance of Matyas–Meyer–Oseas and Miyaguchi–Preneel.** For
`f(h, m) = E_h(m) + m` and for `f(h, m) = E_h(m) + m + h`, every initial value `h₀` and
every adversary `A` making at most `q` forward or inverse queries to a uniformly random
cipher `E` with key space `B`: the probability that `A` outputs a collision of `f`, or a
preimage of `h₀`, is at most `Q (Q + 1) / |B|` with `Q = q + 2`. -/
theorem mmo_mp_cr {B : Type} [Fintype B] [DecidableEq B] [AddCommGroup B] (h₀ : B) (q : ℕ)
    (A : OComp (Query B B) B ((B × B) × (B × B))) (hA : A.Bounded q) :
    advComp mmo h₀ A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B ∧
    advComp mp h₀ A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B := by
  sorry

end CityICM
