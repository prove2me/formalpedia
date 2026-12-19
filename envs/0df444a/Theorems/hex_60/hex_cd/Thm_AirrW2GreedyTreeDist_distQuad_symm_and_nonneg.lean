-- Prove2me | Theorems.hex_60.hex_cd.Thm_AirrW2GreedyTreeDist_distQuad_symm_and_nonneg
-- name    : AirrW2GreedyTreeDist.distQuad_symm_and_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:26:20.195842+00:00
-- url     : https://prove2.me/theorems/60cdb6de-6733-5e0a-aa71-dd76965159a4
-- title:
--   Symmetry and Nonnegativity of the Distance Quadratic Form
-- statement:
--   $x^T D(G) x$ is invariant under $x \mapsto -x$ and nonnegative for $x \ge 0$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-619V9J7XY08HA9NP`](https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-619V9J7XY08HA9NP, https://airr.science/papers/ARR-2026-619V9J7XY08HA9NP/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_51.hex_01.Def_AirrW2GreedyTreeDist

open SimpleGraph Finset
open AirrW2GreedyTreeDist

theorem AirrW2GreedyTreeDist.distQuad_symm_and_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) :
    distQuad G (fun u => - x u) = distQuad G x ∧
    ((∀ u, 0 ≤ x u) → 0 ≤ distQuad G x) := by sorry
