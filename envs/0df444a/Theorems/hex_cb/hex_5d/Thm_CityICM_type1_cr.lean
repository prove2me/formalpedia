-- Prove2me | Theorems.hex_cb.hex_5d.Thm_CityICM_type1_cr
-- name    : CityICM.type1_cr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:12.336+00:00
-- url     : https://prove2.me/theorems/cb5d3570-9777-5b7b-b927-98a3e3a4ab34
-- title:
--   Collision resistance of E_k(x) + φ_k(x) on the query transcript
-- statement:
--   Let $\varphi_k:B\to B$ be injective for every key $k$ and $f^E(k,x)=E_k(x)+\varphi_k(x)$. For every initial value $h_0$ and every adversary making at most $q$ forward or inverse queries to a uniformly random cipher $E$, let $P$ be the list of points $(k,x)$ it has queried (an inverse query $(k,y)$ contributes $(k,E_k^{-1}(y))$). Then
--   $$\Pr_E\big[\exists p\in P:\ f^E(p)=h_0\ \text{ or }\ \exists p\ne p'\in P:\ f^E(p)=f^E(p')\big]\le\frac{q(q+1)}{|B|}.$$
-- source:
--   J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066 (the bound on Adv^comp for the group-1 compression functions; cited by content, internal numbering not checked); M. Stam, Blockcipher-Based Hashing Revisited, FSE 2009, https://eprint.iacr.org/2008/071 (generality of the Type-I condition)

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Collision resistance of `E_k(x) + φ_k(x)`.** Let `φ_k` be injective for every key
`k` and `f^E(k, x) = E_k(x) + φ_k(x)`. For every initial value `h₀` and every adversary
making at most `q` forward or inverse queries to a uniformly random cipher `E`, the
probability that among the points `(k, x)` it has queried there are two distinct ones
with the same `f^E`-value, or one with `f^E`-value `h₀`, is at most `q (q + 1) / |B|`. -/
theorem type1_cr {K B α : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    [AddCommGroup B] (φ : K → B → B) (hφ : ∀ k, Function.Injective (φ k)) (h₀ : B)
    (q : ℕ) (A : OComp (Query K B) B α) (hA : A.Bounded q) :
    prob (fun E : Cipher K B => ListWin (type1 φ E) h₀ (points E A)) ≤
      (q * (q + 1) : ℝ) / Fintype.card B := by
  sorry

end CityICM
