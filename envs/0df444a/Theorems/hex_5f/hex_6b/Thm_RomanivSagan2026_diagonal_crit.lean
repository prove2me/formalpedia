-- Prove2me | Theorems.hex_5f.hex_6b.Thm_RomanivSagan2026_diagonal_crit
-- name    : RomanivSagan2026.diagonal_crit
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:51:17.336223+00:00
-- url     : https://prove2.me/theorems/5f6b82ed-a445-5987-b261-213b3892041b
-- title:
--   Theorem 5(3): diagonalizable matrices with distinct eigenvalues over a domain
-- statement:
--   Over a commutative domain, if $A=PDP^{-1}$ with $D=\mathrm{diag}(d_1,\dots,d_n)$, $n\ge2$, $d_i$ pairwise distinct, then $A\in\mathrm{SClear}_{ur}\iff A\in\mathrm{SClear}_{sr}\iff$ each $d_i$ is a unit or a sum of two units.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 5, Theorem 5(3)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem diagonal_crit {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) (hn : 2 ≤ n)
    (d : Fin n → R) (hd : Function.Injective d) (P Q A : Matrix (Fin n) (Fin n) R)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A = P * Matrix.diagonal d * Q) :
    (IsSClearUR A ↔ IsSClearSR A) ∧
    (IsSClearSR A ↔ ∀ i, IsUnit (d i) ∨ IsTwoGood (d i)) := by sorry

end RomanivSagan2026
