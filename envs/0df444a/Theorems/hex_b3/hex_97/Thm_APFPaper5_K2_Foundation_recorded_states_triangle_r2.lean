-- Prove2me | Theorems.hex_b3.hex_97.Thm_APFPaper5_K2_Foundation_recorded_states_triangle_r2
-- name    : APFPaper5.K2.Foundation.recorded_states_triangle_r2
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:55:40.13418+00:00
-- url     : https://prove2.me/theorems/b397574d-ce27-52cc-b554-6a5c4e73d3ba
-- title:
--   Three states’ recorded lists obey the overlap bound
-- statement:
--   Fix one finite set of tested distinctions carried by the original occupant. At each of three supplied physical possibility classes in that context, retain the selected distinctions that read true. On the whole protocol’s finite kept set, mark the records needed by that true subfamily. If R(x,y) is the context-price-weighted overlap between the two marked record sets, then R(x,y)+R(x,z)−R(y,z) ≤ R(x,x). This concerns the recorded profiles of the three classes. Actual occurrence or execution from any of those classes is a separate condition.
-- source:
--   ['Theorems.Thm_APFPaper5_K2_recorded_classes:177; USB pullbacks v58 batch B; SHA-256 723174b6a77f546ff3e254cbe18930f113fce520b6db9d0ac87f426580d1edbd']

import Theorems.hex_7c.hex_5d.Thm_APFPaper5_K1_Foundation_atomTable_triangle

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
universe uX uD uW

theorem APFPaper5.K2.Foundation.recorded_states_triangle_r2 {X : Type uX} {D : Type uD} {W : Type uW} [Fintype W]
    (w : W → ℝ) (hw : ∀ a, 0 ≤ w a) (keeps : Finset D → W → Bool)
    (reads : D → X → Bool) (S : Finset D) (x y z : X) :
    let held := fun t : X => S.filter (fun i => reads i t = true)
    let recorded := fun (t : X) (a : W) => ind (keeps (held t) a)
    let form := fun (u v : W → ℝ) => ∑ a, w a * (u a * v a)
    form (recorded x) (recorded y) + form (recorded x) (recorded z) -
      form (recorded y) (recorded z) ≤ form (recorded x) (recorded x) := by sorry
