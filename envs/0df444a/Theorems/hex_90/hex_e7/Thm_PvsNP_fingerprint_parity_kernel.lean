-- Prove2me | Theorems.hex_90.hex_e7.Thm_PvsNP_fingerprint_parity_kernel
-- name    : PvsNP.fingerprint_parity_kernel
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T03:35:52.486897+00:00
-- url     : https://prove2.me/theorems/90e79753-6a7f-412a-8f43-d979c9653220
-- title:
--   Evaluations in a finite extension can hide the value at an unqueried scalar
-- statement:
--   Let K ⊆ L be a finite-dimensional field extension, and let a be a scalar in K. For any finite set of query points in L avoiding the image of a, there is a polynomial over K which vanishes at all the queried points and takes a nonzero value at a. Its degree is at most the number of query points times the extension degree.
-- source:
--   A black-box query lower bound for determining coefficient parity from finite-field fingerprints.

import Mathlib

open Polynomial
open scoped BigOperators

set_option autoImplicit false

theorem PvsNP.fingerprint_parity_kernel {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (queries : Finset L) (target : K)
    (avoid : ∀ x ∈ queries, x ≠ algebraMap K L target) :
    ∃ p : K[X],
      p.eval target ≠ 0 ∧
      p.natDegree ≤ queries.card * Module.finrank K L ∧
      ∀ x ∈ queries, aeval x p = 0 := by sorry
