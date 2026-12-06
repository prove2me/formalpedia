-- Prove2me | Theorems.hex_c8.hex_bf.Thm_WeakCosmicCensorship_metric_completeness
-- name    : WeakCosmicCensorship.metric_completeness
-- status  : Open
-- author  : @BishopWolf
-- created : 2026-12-06T01:39:51.850334+00:00
-- url     : https://prove2.me/theorems/c8bffafd-0be0-5fc0-bbb2-b71d58295a8d
-- title:
--   Tetrad completeness of the induced metric and the normal
-- statement:
--   Let $g$ be a symmetric, invertible spacetime metric, $\iota$ an immersion of the three-dimensional slice with frame $e_a{}^A = \partial\iota^A/\partial x^a$, and $n$ a unit timelike normal orthogonal to the frame. Then the inverse metric splits as $$g^{AB} = h^{ab}\,e_a{}^A e_b{}^B - n^A n^B,$$ where $h_{ab} = g_{AB}e_a{}^A e_b{}^B$ is the induced metric and $h^{ab}$ its inverse. This is the completeness relation of the tetrad formed by the frame and the normal; it is what turns a contraction of ambient tensors with the inverse metric into a contraction with the inverse induced metric plus a normal term, and hence the step that connects the contracted vacuum equations to the tangential constraint equations.
-- source:
--   Physlib gravitation branch, weak cosmic censorship development

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship
/-- The tetrad completeness relation: the ambient inverse metric splits into the inverse of the
induced metric on the slice, pulled back with the frame, minus the outer product of the unit normal. -/
theorem metric_completeness (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (x : Coords3)
    (himm : ∀ v : Coords3, v ≠ 0 → Matrix.mulVec (jac34 ι x) v ≠ 0)
    (hinv : IsUnit (g (ι x)).det)
    (hsym : ∀ a b : Fin 4, g (ι x) a b = g (ι x) b a)
    (hunit : gip g (ι x) (n x) (n x) = -1)
    (horth : ∀ b : Fin 3, ∑ A : Fin 4, ∑ B : Fin 4,
      g (ι x) A B * n x A * jac34 ι x B b = 0)
    (A B : Fin 4) :
    ginv g (ι x) A B
      = (∑ a : Fin 3, ∑ b : Fin 3,
          ginv3 (inducedMetric g ι) x a b * jac34 ι x A a * jac34 ι x B b)
        - n x A * n x B :=
  sorry
end WeakCosmicCensorship
