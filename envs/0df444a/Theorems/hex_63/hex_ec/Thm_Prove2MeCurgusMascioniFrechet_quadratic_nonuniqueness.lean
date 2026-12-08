-- Prove2me | Theorems.hex_63.hex_ec.Thm_Prove2MeCurgusMascioniFrechet_quadratic_nonuniqueness
-- name    : Prove2MeCurgusMascioniFrechet.quadratic_nonuniqueness
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:38.696772+00:00
-- url     : https://prove2.me/theorems/63ec8d73-10e2-595e-9353-d08d21f0d274
-- title:
--   A continuum of maximizing root diameters
-- statement:
--   For the quadratic operator I plus one half of the second derivative, the maximum distance is one. Every polynomial X²−w for real w in [0,1] attains it, with root diameter 2√w. [Original source](https://arxiv.org/abs/math/0502027) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/curgus-mascioni-frechet/FORMALIZATION.md)
-- source:
--   Ćurgus and Mascioni, Perturbations of roots under linear transformations of polynomials, §8 and Example 12.3, https://arxiv.org/abs/math/0502027

import Definitions.hex_9e.hex_6a.Def_Prove2MeCurgusMascioniFrechet

open Prove2MeCurgusMascioniFrechet

open scoped BigOperators

theorem Prove2MeCurgusMascioniFrechet.quadratic_nonuniqueness :
    let T := differential (n:=2) ![(1:ℂ), 0, 1/2]
    maxShift T 2=1 ∧
    ∀ w ∈ Set.Icc (0 : ℝ) 1,
      let f : Polynomial ℂ := Polynomial.X^2-Polynomial.C (w : ℂ)
      bottleneck f (T f)=1 ∧ diameter f=2*Real.sqrt w := by sorry
