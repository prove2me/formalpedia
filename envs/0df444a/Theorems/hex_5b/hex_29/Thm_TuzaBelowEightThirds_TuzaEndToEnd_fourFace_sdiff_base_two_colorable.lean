-- Prove2me | Theorems.hex_5b.hex_29.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_sdiff_base_two_colorable
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.fourFace_sdiff_base_two_colorable
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:52.291219+00:00
-- url     : https://prove2.me/theorems/5b2927cf-b2c3-52d5-99ae-6080d2aca174
-- title:
--   Deleting the base cover from any four-face domain leaves a 2-colorable graph
-- statement:
--   Let $\mathrm{fc} : \mathrm{FourFaceCase}(V, T_1, T_2, T_3, T_4)$ be a classified four-face domain with domain edge union $E_{\mathrm{dom}} = E(T_1) \cup E(T_2) \cup E(T_3) \cup E(T_4)$ and base cover set $\mathrm{fourFaceBase}(\mathrm{fc})$. Then $E_{\mathrm{dom}} \setminus \mathrm{fourFaceBase}(\mathrm{fc})$ is bipartite (2-colorable):
--
--   $$
--   \exists\, f : V \to \mathrm{Bool},\quad \forall\, e \in E_{\mathrm{dom}} \setminus \mathrm{fourFaceBase}(\mathrm{fc}),\quad \mathrm{isCross}(f, e) = \mathrm{true}.
--   $$
--
--   Because a 2-colorable edge set contains no triangle, this lemma rules out the possibility that all three extra edges $\{xw, wz, xz\}$ of a Case 3 domain lie outside $S_0$ inside a single other domain in the proof of the regional cover bound.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.fourFace_sdiff_base_two_colorable {T₁ T₂ T₃ T₄ : Finset V}
    (fc : FourFaceCase V T₁ T₂ T₃ T₄) :
    ∃ f : V → Bool, ∀ e ∈ (triEdges T₁ ∪ triEdges T₂ ∪ triEdges T₃ ∪ triEdges T₄) \ fourFaceBase fc,
      isCross f e = true := by sorry
