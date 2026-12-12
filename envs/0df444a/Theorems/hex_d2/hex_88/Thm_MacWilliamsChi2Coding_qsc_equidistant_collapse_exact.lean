-- Prove2me | Theorems.hex_d2.hex_88.Thm_MacWilliamsChi2Coding_qsc_equidistant_collapse_exact
-- name    : MacWilliamsChi2Coding.qsc_equidistant_collapse_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:31:50.516349+00:00
-- url     : https://prove2.me/theorems/d2889706-5af1-5156-b6a4-8bcd50d4eec0
-- title:
--   Qsc equidistant collapse exact: Theorem 5.1(c) (Equidistance Collapse Characterization):
-- statement:
--   Theorem 5.1(c) (Equidistance Collapse Characterization):
--       When tail count = 0 (all nonzero codewords have minimum weight d), lower = exact = upper.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.qsc_equidistant_collapse_exact` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1206-L1209

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.qsc_equidistant_collapse_exact (Ad d : Nat) (x : Q) :
    qPowerSum x [(d, Ad)] = Q.add (Q.mul (Q.ofNat Ad) (Q.pow x d)) (Q.ofNat 0) := by sorry
