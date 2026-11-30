-- Prove2me | Theorems.hex_da.hex_0a.Thm_CountingMatroid_Analysis_IntersectionSearchCost_cost_augmentOnce_le
-- name    : CountingMatroid.Analysis.IntersectionSearchCost.cost_augmentOnce_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-24T16:43:33.483549+00:00
-- url     : https://prove2.me/theorems/da0ab5e2-d80b-4c36-bcd5-13f45b00ea57
-- title:
--   Quintic charged-cost bound for one augmentation
-- statement:
--   For a charged computation $A$, write $c_{\mathrm{op}}(A)$ for its natural-number cost in operation category $\mathrm{op}$. These are abstract charged-operation counters; no concrete physical-bit implementation is asserted. Let $n\in\mathbb N$, let $o_1,o_2$ be arbitrary Boolean subset-oracle functions on $[n]$, and let $I\subseteq[n]$. One augmentation builds the oracle-defined exchange graph, performs bounded path search, and toggles at most $n$ returned elements. For every operation category,
--
--   $$c_{\mathrm{op}}(\mathrm{augmentOnce}(o_1,o_2,I))\le60(n+1)^5.$$
--
--   No matroid-correctness or independence promise is needed for this unconditional accounting bound.
-- source:
--   https://github.com/meelgroup/counting-matroid/blob/dd16a4628fdb095c58fe0f3dfd8e353c6e97443c/CountingMatroid/Analysis/IntersectionSearchCost.lean#L195-L225

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_23.hex_7d.Def_CountingMatroid_Analysis_IntersectionSearch
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF

namespace CountingMatroid.Analysis.IntersectionSearchCost
end CountingMatroid.Analysis.IntersectionSearchCost
namespace Arlib
end Arlib
set_option autoImplicit false

/-!
Uniform resource obligation for the concrete capped exchange-graph solver.
The proved bound composes table and fold accounting through graph construction,
frozen breadth-first layers, sink selection, and at most `n` toggles, then
through the `r`-round solver.
It is independent of all matroid and exact-oracle promises.
-/

namespace CountingMatroid.Analysis.IntersectionSearchCost
end CountingMatroid.Analysis.IntersectionSearchCost
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.IntersectionSearchCost

open CountingMatroid.Model CountingMatroid.Model.Operations
open CountingMatroid.Model.Subroutines
open CountingMatroid.Analysis.IntersectionSearch

theorem CountingMatroid.Analysis.IntersectionSearchCost.cost_augmentOnce_le {n : ℕ} (o₁ o₂ : IndependenceOracle n)
    (I : Finset (Fin n)) (op : Op) :
    (augmentOnce o₁ o₂ I).cost op ≤ 60 * (n + 1) ^ 5 := by sorry
