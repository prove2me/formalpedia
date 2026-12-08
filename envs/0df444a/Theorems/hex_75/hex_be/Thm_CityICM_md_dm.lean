-- Prove2me | Theorems.hex_75.hex_be.Thm_CityICM_md_dm
-- name    : CityICM.md_dm
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:11.387486+00:00
-- url     : https://prove2.me/theorems/75bedff4-22d1-5710-b03f-feb5407315f8
-- title:
--   Merkle–Damgård over Davies–Meyer is collision resistant in the ideal-cipher model
-- statement:
--   Let $H^E$ be plain Merkle–Damgård iteration of $\mathrm{dm}^E(h,m)=E_m(h)+h$ from an arbitrary initial value $h_0$, on lists of blocks, without padding or length strengthening. For every adversary making at most $q$ forward or inverse queries to a uniformly random cipher $E$ and outputting two lists $M,M'$ of at most $L$ blocks each,
--   $$\Pr_E\big[M\ne M'\wedge H^E(M)=H^E(M')\big]\le\frac{(q+2L)(q+2L+1)}{|B|}.$$
--   This is $Q(Q+1)/|B|$ with $Q=q+2L$: the block-cipher calls needed to hash the two outputs are counted as queries.
-- source:
--   J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066 (the Merkle–Damgård lemma for the ideal-cipher model combined with collision resistance of the group-1 schemes, for Davies–Meyer; cited by content, internal numbering not checked)

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Collision resistance of Merkle–Damgård with Davies–Meyer in the ideal-cipher
model.** Let `H^E(m₁ … m_ℓ)` be the plain Merkle–Damgård iteration of
`f(h, m) = E_m(h) + h` from an arbitrary initial value `h₀`, without padding or length
strengthening. For every adversary `A` that makes at most `q` forward or inverse queries
to a uniformly random cipher `E` and outputs two lists of at most `L` message blocks
each, the probability that the lists are distinct and have the same hash is at most
`Q (Q + 1) / |B|` with `Q = q + 2 L` (the block-cipher calls needed to hash the two
outputs count as queries). -/
theorem md_dm {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    [AddCommGroup B] (h₀ : B) (q L : ℕ) (A : OComp (Query K B) B (List K × List K))
    (hA : A.Bounded q)
    (hL : ∀ O : Query K B → B, (A.eval O).1.length ≤ L ∧ (A.eval O).2.length ≤ L) :
    prob (fun E : Cipher K B =>
      (A.eval (icO E)).1 ≠ (A.eval (icO E)).2 ∧
        mdHash (dm E) h₀ (A.eval (icO E)).1 = mdHash (dm E) h₀ (A.eval (icO E)).2) ≤
      ((q + 2 * L) * (q + 2 * L + 1) : ℝ) / Fintype.card B := by
  sorry

end CityICM
