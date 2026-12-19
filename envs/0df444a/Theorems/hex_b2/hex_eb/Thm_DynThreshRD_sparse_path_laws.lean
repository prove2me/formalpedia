-- Prove2me | Theorems.hex_b2.hex_eb.Thm_DynThreshRD_sparse_path_laws
-- name    : DynThreshRD.sparse_path_laws
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:52:57.799889+00:00
-- url     : https://prove2.me/theorems/b2eb02a2-33d9-51c5-8aa4-d6e96924d271
-- title:
--   Trajectory and continuation laws for the one-visit model
-- statement:
--   For the one-visit design, its g-formula trajectory law is the mixture obtained by drawing the geometric label and then its scheduled mark. After a nonempty history with initial label $j$ the continuation law equals the pushforward of the scheduled mark law by the map that keeps the past and fills the future with that mark at the visit:
--   $$P(\cdot\mid s)=\operatorname{Law}(\operatorname{fill}(s,j,Z)),\qquad Z\sim\nu_j.$$
--   The assertion also covers histories whose scheduled visit is already in the past. These identities make the conditional returns and empirical moments of this model computable.
-- source:
--   Counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Lemma C.5, pp. 50–52; explicit g-formula (3) for the single-visit variant in the mission discussion.

import Definitions.hex_6c.hex_0c.Def_DynThreshRD_SparsePaths
open MeasureTheory ProbabilityTheory

namespace DynThreshRD
open SparseDesign in
theorem sparse_path_laws :
    law model 0 = trajectoryMixture ∧
    ∀ (t : ℕ) (s : PHist (t+1)), contLaw model 0 (t+1) s =
      (scheduled ⌊first s⌋₊).map (fill s ⌊first s⌋₊) := by sorry
end DynThreshRD
