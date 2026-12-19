-- Prove2me | Theorems.hex_6a.hex_08.Thm_P06_SparseBooleanRepair
-- name    : P06_SparseBooleanRepair
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:54:11.638642+00:00
-- url     : https://prove2.me/theorems/6a08f637-5195-571f-85d5-d61ca162cb45
-- title:
--   Sparse Boolean identities lift to ordinary polynomial identities with linear factor cost
-- statement:
--   Over F₂, let F_j be products of factors x_i or 1+x_i, and let C₀(Y) be a listed sum of nonempty source monomials t, with repetitions allowed. Write D_t for the number of literal factors after substituting F in t, and suppose |t| ≤ d and D_t ≤ D for each listed term. If C₀(F) equals one on every Boolean input, there is a repair R(x,Z), homogeneous linear in the Boolean slots Z and independent of Y, of total degree at most max(D−1,0). Both R and C₀+R vanish when Y and Z are zero. Substituting Y_j=F_j and Z_i=x_i²+x_i into C₀+R gives the constant one in the ordinary polynomial ring. The corrected polynomial has degree at most max(d,D−1) with truncated subtraction, and can be built with at most Σ_t (|t|+5D_t+2) binary addition and multiplication gates, with shared wires and free inputs 0, 1 and variables.
-- source:
--   P06:v3:20261218T060545Z:01, Linear-factor-cost ordinary repair for sparse Boolean identities in native CNF source slots. The formal construction uses a recurrence for repeated factors.

import Definitions.hex_18.hex_ce.Def_P06_SparseBooleanRepairModel
open SparseRepair MvPolynomial

theorem P06_SparseBooleanRepair {n m : Nat} (F : Native n m) (ts : List (Term m)) (d D : Nat)
    (hne : ∀ t ∈ ts, t ≠ []) (hd : ∀ t ∈ ts, t.length ≤ d)
    (hD : ∀ t ∈ ts, (t.flatMap F).length ≤ D)
    (hcube : ∀ a : Fin n → K, eval a (spec F (original ts)) = 1) :
    SparseRepair.Statement F ts d D := by sorry
