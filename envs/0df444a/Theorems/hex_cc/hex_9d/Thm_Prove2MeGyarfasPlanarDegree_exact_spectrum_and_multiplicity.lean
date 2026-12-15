-- Prove2me | Theorems.hex_cc.hex_9d.Thm_Prove2MeGyarfasPlanarDegree_exact_spectrum_and_multiplicity
-- name    : Prove2MeGyarfasPlanarDegree.exact_spectrum_and_multiplicity
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:38:32.951399+00:00
-- url     : https://prove2.me/theorems/cc9d290f-bd53-5897-a6bf-dee6dca8ef40
-- title:
--   The all-order construction with exact degree counts
-- statement:
--   For all n≥16 there is a noncollinear n-point set in the rational affine plane. Each incident line-count degree occurs at most twice, and one occurs exactly twice. Writing k=floor(n/2) and e=n mod 2, the degree spectrum is the inclusive interval from k+1−floor(k/2) to 2k+e−3. [Original source](https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gyarfas-planar-degree-repetition/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gyarfas-planar-degree-repetition/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/gyarfas-planar-degree-repetition/FORMALIZATION.md)
-- source:
--   András Gyárfás, Erdős problems on irregularities of line sizes and point degrees, §4, Problem 4, https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf

import Definitions.hex_0a.hex_7e.Def_Prove2MeGyarfasPlanarDegree

open Prove2MeGyarfasPlanarDegree

open scoped BigOperators

theorem Prove2MeGyarfasPlanarDegree.exact_spectrum_and_multiplicity (n : ℕ) (_hn : 16 ≤ n) :
    let k := n/2
    let e := n%2
    ∃ S : Finset (ℚ×ℚ), S.card=n ∧ Noncollinear S ∧
      (∀ d : ℕ, multiplicity S d ≤ 2) ∧ (∃ d : ℕ, multiplicity S d=2) ∧
      {d : ℕ | ∃ p ∈ S, degree S p=d} = Set.Icc (k+1-k/2) (2*k+e-3) := by sorry
