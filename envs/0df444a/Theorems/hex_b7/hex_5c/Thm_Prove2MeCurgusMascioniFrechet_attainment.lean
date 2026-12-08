-- Prove2me | Theorems.hex_b7.hex_5c.Thm_Prove2MeCurgusMascioniFrechet_attainment
-- name    : Prove2MeCurgusMascioniFrechet.attainment
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:21.612172+00:00
-- url     : https://prove2.me/theorems/b75cd9ef-5f18-52a0-92bd-118e6169568d
-- title:
--   Attainment in every nontrivial degree-at-most space
-- statement:
--   For every n≥1 and every differential operator of order at most n with nonzero constant term, some complex polynomial of positive degree at most n attains the maximum possible root bottleneck distance from its image. [Original source](https://arxiv.org/abs/math/0502027) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/FORMALIZATION.md)
-- source:
--   Ćurgus and Mascioni, Perturbations of roots under linear transformations of polynomials, §8 and Example 12.3, https://arxiv.org/abs/math/0502027

import Definitions.hex_9e.hex_6a.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.attainment (n : ℕ) (_hn : 1 ≤ n) (a : Fin (n+1) → ℂ) (_ha : a 0 ≠ 0) :
    ∃ f : Polynomial ℂ, 0 < f.natDegree ∧ f.natDegree ≤ n ∧
      bottleneck f (differential a f) = maxShift (differential a) n := by sorry
