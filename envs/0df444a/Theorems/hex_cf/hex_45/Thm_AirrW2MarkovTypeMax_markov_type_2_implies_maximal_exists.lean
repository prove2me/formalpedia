-- Prove2me | Theorems.hex_cf.hex_45.Thm_AirrW2MarkovTypeMax_markov_type_2_implies_maximal_exists
-- name    : AirrW2MarkovTypeMax.markov_type_2_implies_maximal_exists
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:43:46.901848+00:00
-- url     : https://prove2.me/theorems/cf45f119-c689-5e60-a676-d2b948c919bb
-- title:
--   Qualitative Maximal Markov Type at $p = 2$
-- statement:
--   Warm-up: prove there exists a universal constant $K > 0$ such that Markov type $2$ implies maximal Markov type $2$ with constant $K M$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-5M83FN6Y0E9VBRPV`](https://airr.science/papers/ARR-2026-5M83FN6Y0E9VBRPV/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-5M83FN6Y0E9VBRPV, https://airr.science/papers/ARR-2026-5M83FN6Y0E9VBRPV/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8e.hex_b7.Def_AirrW2MarkovTypeMax

open Finset
open AirrW2MarkovTypeMax

theorem AirrW2MarkovTypeMax.markov_type_2_implies_maximal_exists :
    ∃ K : ℝ, 0 < K ∧
      ∀ (X : Type) [MetricSpace X] (M : ℝ),
        HasMarkovType X 2 M → HasMaxMarkovType X 2 (K * M) := by sorry
