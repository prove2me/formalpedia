-- Prove2me | Theorems.hex_8b.hex_30.Thm_PPSLattice_EventApprox_bind_point
-- name    : PPSLattice.EventApprox.bind_point
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:28:20.000092+00:00
-- url     : https://prove2.me/theorems/8b3016ed-a519-5fd0-ae57-b1afc57f9cbc
-- title:
--   Additive event approximation controls every randomized test output
-- statement:
--   If two discrete laws have additive event error at most ε, running the same randomized test on a sample from either law changes the probability of any fixed output of the test by at most ε.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission, §3 (statistical closeness and computational indistinguishability), §3.1 and Assumption 3.4, and §4.4 (hybrid arguments). These are general lemmas underlying the finite-coin implementation.

import Mathlib
import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec

open PPSLattice
open scoped ENNReal BigOperators

theorem PPSLattice.EventApprox.bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by sorry
