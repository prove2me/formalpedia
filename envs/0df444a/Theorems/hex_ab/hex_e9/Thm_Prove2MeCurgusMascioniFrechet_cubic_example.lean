-- Prove2me | Theorems.hex_ab.hex_e9.Thm_Prove2MeCurgusMascioniFrechet_cubic_example
-- name    : Prove2MeCurgusMascioniFrechet.cubic_example
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:18:06.789323+00:00
-- url     : https://prove2.me/theorems/abe9d838-0ab2-5894-b2ad-1679a164dee6
-- title:
--   The original cubic operator’s exact value and equality cases
-- statement:
--   For I+(2/3)D+(2/9)D²−(4/27)D³, the degree-at-most-three maximum is two. A nonconstant polynomial of degree at most three attains it exactly when it is a nonzero scalar multiple of a translate of (X−1)²(X+1). [Original source](https://arxiv.org/abs/math/0502027) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/FORMALIZATION.md)
-- source:
--   Ćurgus and Mascioni, Perturbations of roots under linear transformations of polynomials, §8 and Example 12.3, https://arxiv.org/abs/math/0502027

import Definitions.hex_9e.hex_6a.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.cubic_example :
    let T := differential (n:=3) ![(1:ℂ),2/3,2/9,-4/27]
    maxShift T 3=2 ∧
    ∀ f : Polynomial ℂ, 0 < f.natDegree → f.natDegree ≤ 3 →
      (bottleneck f (T f)=2 ↔ ∃ c b : ℂ, c ≠ 0 ∧
        f=Polynomial.C c*((Polynomial.X-Polynomial.C b-1)^2*
          (Polynomial.X-Polynomial.C b+1))) := by sorry
