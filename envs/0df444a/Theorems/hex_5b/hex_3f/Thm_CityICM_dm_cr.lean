-- Prove2me | Theorems.hex_5b.hex_3f.Thm_CityICM_dm_cr
-- name    : CityICM.dm_cr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:08.69727+00:00
-- url     : https://prove2.me/theorems/5b3f03f5-9351-5dec-9ae2-f042ebd8abf3
-- title:
--   Davies–Meyer is collision resistant in the ideal-cipher model
-- statement:
--   Let $\mathrm{dm}^E(h,m)=E_m(h)+h$. For every initial value $h_0$ and every adversary $A$ making at most $q$ forward or inverse queries to a uniformly random cipher $E$ and outputting $(p,p')$,
--   $$\Pr_E\big[(p\ne p'\wedge\mathrm{dm}^E(p)=\mathrm{dm}^E(p'))\ \vee\ \mathrm{dm}^E(p)=h_0\big]\le\frac{(q+2)(q+3)}{|B|},$$
--   and the same bound holds for the collision event alone. This is the bound $Q(Q+1)/|B|$ with $Q=q+2$: the game evaluates $\mathrm{dm}^E$ on the two outputs itself, and these two evaluations are counted as queries.
-- source:
--   J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066 (collision resistance of the group-1 compression functions, specialised to Davies–Meyer; cited by content, internal numbering not checked)

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Collision resistance of Davies–Meyer in the ideal-cipher model.** For every initial
value `h₀` and every adversary `A` making at most `q` forward or inverse queries to a
uniformly random cipher `E`, the probability that `A` outputs `(h, m) ≠ (h', m')` with
`E_m(h) + h = E_{m'}(h') + h'`, or `(h, m)` with `E_m(h) + h = h₀`, is at most
`Q (Q + 1) / |B|` with `Q = q + 2` (the two output points count as queries). In
particular the same bound holds for the collision probability alone. -/
theorem dm_cr {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    [AddCommGroup B] (h₀ : B) (q : ℕ) (A : OComp (Query K B) B ((B × K) × (B × K)))
    (hA : A.Bounded q) :
    advComp dm h₀ A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B ∧
    advColl dm A ≤ ((q + 2) * (q + 3) : ℝ) / Fintype.card B := by
  sorry

end CityICM
