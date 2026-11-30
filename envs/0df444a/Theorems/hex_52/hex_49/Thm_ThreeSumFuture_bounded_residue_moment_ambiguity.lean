-- Prove2me | Theorems.hex_52.hex_49.Thm_ThreeSumFuture_bounded_residue_moment_ambiguity
-- name    : ThreeSumFuture.bounded_residue_moment_ambiguity
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:41:45.856937+00:00
-- url     : https://prove2.me/theorems/5249be45-c07d-54b6-835f-2b74445baaab
-- title:
--   All bounded-modulus moment tables can agree on unit-weight 3SUM groups with opposite answers
-- statement:
--   Consider every integer modulus from 1 through R, every residue, and every moment of order 0 through d. For inputs supported in [0,N), if (N^(d+1)+1)^((d+1)R^2) < 2^N, there exist two equal-sized subsets and a common target whose membership differs, yet all of these full tables agree exactly. With a singleton operand containing zero these are Cartesian pair-sum groups with unit weights. This rules out exact reporting from these tables alone, even when the next table is selected adaptively after earlier readings.
-- source:
--   Finite counting obstruction for the modular moment reporter in the Prove2Me 3SUM mission. The application complements the deterministic coprime thinning criterion and the positive Hankel support test. The proof uses the standard finite pigeonhole principle. https://prove2.me/theorems/f3d02372-09c9-532b-a04d-761eae1d6570

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open scoped BigOperators

theorem ThreeSumFuture.bounded_residue_moment_ambiguity (N R d : ℕ) (hN : 0 < N) (hR : 0 < R)
    (hcount : (N^(d+1)+1)^((d+1)*R*R) < 2^N) :
    ∃ (A B : Finset (Fin N)) (a : Fin N), A.card = B.card ∧
      ¬(a ∈ A ↔ a ∈ B) ∧
      ∀ m, 1 ≤ m → m ≤ R → ∀ r < m, ∀ k ≤ d,
        (∑ x ∈ A.filter (fun x => x.val % m = r), x.val^k) =
        (∑ x ∈ B.filter (fun x => x.val % m = r), x.val^k) := by sorry
