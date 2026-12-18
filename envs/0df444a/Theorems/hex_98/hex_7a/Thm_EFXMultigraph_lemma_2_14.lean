-- Prove2me | Theorems.hex_98.hex_7a.Thm_EFXMultigraph_lemma_2_14
-- name    : EFXMultigraph.lemma_2_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:52.031405+00:00
-- url     : https://prove2.me/theorems/987a68b2-b153-52dc-ba43-e12c0bdf5973
-- title:
--   Lemma 2.14 — Greedy Orientation (Algorithm 1) constructs a simple allocation
-- statement:
--   Lemma 2.14 (arXiv:2606.18665v1, p. 10). Algorithm 1 constructs a simple allocation: it has an execution, and every allocation it returns is simple.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Lemma 2.14, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 2.14 (arXiv:2606.18665v1, p. 10). Algorithm 1 (Greedy Orientation) constructs a simple
allocation: it has an execution, and every allocation it returns is simple. -/
theorem lemma_2_14 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I) :
    (∃ X, IsGreedyOutput U X) ∧ ∀ X, IsGreedyOutput U X → IsSimple U X := by sorry

end EFXMultigraph
