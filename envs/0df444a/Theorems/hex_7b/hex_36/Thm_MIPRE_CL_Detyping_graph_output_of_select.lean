-- Prove2me | Theorems.hex_7b.hex_36.Thm_MIPRE_CL_Detyping_graph_output_of_select
-- name    : MIPRE.CL.Detyping.graph_output_of_select
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T00:19:56.004318+00:00
-- url     : https://prove2.me/theorems/7b36af75-9c56-4cb5-ae87-eb16ed1205a8
-- title:
--   Every valid local sample is exactly the fixed graph question of its selected type
-- statement:
--   A statement of the module `MIPRE.Foundations.CL.DetypingLaw` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The joint law of detyped questions. On an ordered edge the graph view depends only on the player's own type. Conditioning on the valid-edge event gives the uniform ordered-edge law and one shared uniform content seed, exactly as in `types.tex`, `def:detyped-CL`.
--
--   Every valid local sample is exactly the fixed graph question of its selected type.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.CL
--   open MIPRE.CL.Detyping
--   open Finset Classical
--   variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]
--
--   theorem MIPRE.CL.Detyping.graph_output_of_select (E : T → T → Prop) [DecidableRel E] (w : Bool)
--       (g : Graph.Coord T → ZMod 2) {u : T} (h : select E w g = some u) :
--       (Graph.presentation E w).eval g = view E w u
--   ```
--
--   **Formalization Note** `MIPRE.CL.Detyping.graph_output_of_select` is declared in `MIPRE/Foundations/CL/DetypingLaw.lean`, lines 28–46. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/CL/DetypingLaw.lean#L28-L46; blueprint lem:detype-cl

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_c5.hex_1a.Def_MIPRE_Foundations_CL_Embedding
import Definitions.hex_90.hex_fb.Def_MIPRE_Foundations_CL_Graph
import Definitions.hex_a2.hex_07.Def_MIPRE_Foundations_CL_Detyping
import Definitions.hex_a5.hex_6d.Def_MIPRE_Foundations_CL_DetypingLaw

open MIPRE
open MIPRE.CL
open MIPRE.CL.Detyping
open Finset Classical
set_option linter.unusedSectionVars false
variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι] [DecidableEq ι]

theorem MIPRE.CL.Detyping.graph_output_of_select (E : T → T → Prop) [DecidableRel E] (w : Bool)
    (g : Graph.Coord T → ZMod 2) {u : T} (h : select E w g = some u) :
    (Graph.presentation E w).eval g = view E w u := by sorry
