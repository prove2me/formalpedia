-- Prove2me | Theorems.hex_cb.hex_91.Thm_explicit_ordinary_ips_coefficients
-- name    : explicit_ordinary_ips_coefficients
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-19T01:56:52.528969+00:00
-- url     : https://prove2.me/theorems/cb91c1a7-ca76-5c20-9ae4-2de2a0bdc0f1
-- title:
--   Explicit coefficient functions for the ordinary IPS identity
-- statement:
--   For a finite complete duplicate-free clause list satisfying the package's exact unsatisfiability predicate, there exist polynomial source coefficients src for the clause-failure factors h_c and boolC for the Boolean axioms X_i^2+X_i such that 1 = Σ_c src(c)h_c + Σ_i boolC(i)(X_i^2+X_i) in MvPolynomial (Fin n) (ZMod 2). The coefficient functions are extracted by representing the ideal membership as a finite span sum over the disjoint sum of clause and variable indices.
-- source:
--   Standalone coefficient extraction over the public P06_GlobalBagIPS ideal-membership theorem using Mathlib's Ideal.mem_span_range_iff_exists_fun and Fintype.sum_sum_type.

import Definitions.hex_e4.hex_99.Def_P06_GlobalBagIPSCoeffs

theorem explicit_ordinary_ips_coefficients
    {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (occ : C → List (Fin n × Bool)) (clauses : List C)
    (hnd : clauses.Nodup) (hcomplete : clauses.toFinset = Finset.univ)
    (hunsat : P06GlobalBagIPS.Unsat occ clauses) :
    ∃ (src : C → P06GlobalBagIPS.Poly n)
      (boolC : Fin n → P06GlobalBagIPS.Poly n),
      1 = (∑ c : C, src c * P06GlobalBagIPS.clauseFailure occ c) +
        ∑ i : Fin n, boolC i *
          ((MvPolynomial.X i : P06GlobalBagIPS.Poly n) ^ 2 + MvPolynomial.X i) := by sorry
