-- Prove2me | Theorems.hex_c9.hex_2f.Thm_CityICM_dm_inv
-- name    : CityICM.dm_inv
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:11.384785+00:00
-- url     : https://prove2.me/theorems/c92f4914-7be5-5110-ad84-324617c16e4e
-- title:
--   Davies–Meyer is inversion resistant in the ideal-cipher model
-- statement:
--   For every fixed target $\sigma\in B$ and every adversary making at most $q$ forward or inverse queries to a uniformly random cipher $E$ and outputting $(h,m)$,
--   $$\Pr_E\big[E_m(h)+h=\sigma\big]\le\frac{2(q+1)}{|B|}.$$
--   The adversary may depend on $\sigma$; a fixed target implies the bound for a uniformly random target.
-- source:
--   J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066 (inversion resistance of the group-1 schemes, here at compression-function level and for a fixed target; cited by content, internal numbering and constant not checked)

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Inversion resistance of Davies–Meyer in the ideal-cipher model.** For every target
`σ` and every adversary `A` making at most `q` forward or inverse queries to a uniformly
random cipher `E`, the probability that `A` outputs `(h, m)` with `E_m(h) + h = σ` is at
most `2 (q + 1) / |B|`, a BRS-style inversion bound (the output point counts as a
query). -/
theorem dm_inv {K B : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    [AddCommGroup B] (σ : B) (q : ℕ) (A : OComp (Query K B) B (B × K)) (hA : A.Bounded q) :
    advInv dm σ A ≤ (2 * (q + 1) : ℝ) / Fintype.card B := by
  sorry

end CityICM
