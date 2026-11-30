-- Prove2me | Theorems.hex_a8.hex_74.Thm_QAlgorithms_Papers_Independent_Extend50_P33_lemma26
-- name    : QAlgorithms.Papers.Independent.Extend50.P33.lemma26
-- status  : Open
-- author  : @Gohan
-- created : 2026-10-29T10:08:28.036075+00:00
-- url     : https://prove2.me/theorems/a8746ef9-ff2b-43f3-aefa-a68d9da9059a
-- title:
--   Lemma 26: weighted predecessor eigenvalue sum
-- statement:
--   Let $d\ge2$ be the local dimension, $N\ge2$ the number of ports, and $n=N+1$. All physical diagrams have height at most $d$. Write $m_\lambda$ for its multiplicity in the natural tensor permutation action, $d_\lambda$ for its Specht dimension, and $P_\lambda$ for the full isotypic projector. The relation $\mu\in\alpha$ means adding one box. For every allowed $\mu\vdash N$, let the sum range over its one-box predecessors, and let $\gamma_\mu(\alpha)$ be the actual physical spectral scalar of Proposition 2. Then
--
--   $$\frac1{m_\mu}\sum_{\alpha\nearrow\mu}\gamma_\mu(\alpha)m_\alpha=N.$$
--
--   The dimensions and multiplicities are computed from the Young modules. This supplies the single-factor trace constraint in the joint dual.
-- source:
--   Port-based teleportation in arbitrary dimension, arXiv:1612.09260v3, PDF p. 25, Lemma 26: weighted predecessor eigenvalue sum

import Definitions.hex_f3.hex_30.Def_QAlgorithms_Papers_Independent_Extend50_P33

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Extend50.P33

attribute [local instance] Classical.propDecidable Classical.decEq

-- Exact accepted type constructors; local notation only reorders Word's arguments.

local notation "Word" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P58.Word r d)

local notation "Op" => (fun d r : ℕ =>
  QAlgorithms.Papers.Independent.Information100.P21.Op
    (QAlgorithms.Papers.Independent.Information100.P58.Word r d))

open QAlgorithms.Papers.Independent.Information100.P07 (support)

open QAlgorithms.Papers.Independent.Gap20.P01 (spechtMatrix)

/-- PDF p.25 Lemma26: actual physical predecessor multiplicities, not free arrays. -/
theorem lemma26 (d k : ℕ) (hd : 2 ≤ d) (b : Schur.Partition d (k+2)) :
    (1/(mult b:ℝ)) * ∑ a : Schur.Partition d (k+1),
      (if Extends a b then pbtBlockEigenvalue a b * mult a else 0) = (k+2:ℕ) := by sorry

end QAlgorithms.Papers.Independent.Extend50.P33

end
