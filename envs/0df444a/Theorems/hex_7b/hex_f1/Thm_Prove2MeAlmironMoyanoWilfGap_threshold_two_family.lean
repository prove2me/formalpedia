-- Prove2me | Theorems.hex_7b.hex_f1.Thm_Prove2MeAlmironMoyanoWilfGap_threshold_two_family
-- name    : Prove2MeAlmironMoyanoWilfGap.threshold_two_family
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:54.385571+00:00
-- url     : https://prove2.me/theorems/7bf1b28d-269d-519d-9e9d-fcb71ef238a4
-- title:
--   The maximum over all gaps is exactly 4−m
-- statement:
--   For every m≥5, the exhibited numerical semigroup has multiplicity m and least positive Wilf threshold two. Over all its gaps g, the largest value of the gap module’s Wilf function at two is the strictly negative integer 4−m. [Original source](https://arxiv.org/html/2012.01358v3#S4.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/LEAN.md)
-- source:
--   Almirón–Moyano-Fernández, Question 4.8, https://arxiv.org/html/2012.01358v3#S4.SS1

import Definitions.hex_8d.hex_ca.Def_Prove2MeAlmironMoyanoWilfGap

open Prove2MeAlmironMoyanoWilfGap

open scoped BigOperators

theorem Prove2MeAlmironMoyanoWilfGap.threshold_two_family (m : ℕ) (hm : 5 ≤ m) :
    let S := T m
    Semigroup S ∧ multiplicity S=m ∧
    IsLeast {k | 0 < k ∧ 0 ≤ wilfValue S k} 2 ∧
    IsGreatest {v | ∃ g : ℕ, g ∉ S ∧ v=wilfValue (GapModule S g) 2} (4-(m : ℤ)) := by sorry
