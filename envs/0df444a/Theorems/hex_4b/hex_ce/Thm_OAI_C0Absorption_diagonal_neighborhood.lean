-- Prove2me | Theorems.hex_4b.hex_ce.Thm_OAI_C0Absorption_diagonal_neighborhood
-- name    : OAI.C0Absorption.diagonal_neighborhood
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T22:34:42.427885+00:00
-- url     : https://prove2.me/theorems/4bce6103-e471-4142-b612-f3ca3a9b4ebd
-- title:
--   Uniform smallness near the diagonal
-- statement:
--   Let $X,Y$ be topological spaces, $G$ a normed group, $q:X\to Y$ continuous at $x$, and $A:Y\times Y\to G$ with $A(u,v)\to g$ as $(u,v)\to(q(x),q(x))$. Then for every $\varepsilon>0$ there is a neighbourhood $s$ of $x$ such that
--   $$
--   \|A(q(y),q(z))-g\|<\varepsilon\qquad(y,z\in s).
--   $$
--
--   A two-variable limit at a diagonal point gives uniform control on a product neighbourhood.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/C0Absorption/FiniteShift.lean#L135-L150

import Mathlib
import Definitions.hex_74.hex_54.Def_C0Absorption
import Definitions.hex_49.hex_bc.Def_OAI_Analysis_C0Absorption_Molecules
import Definitions.hex_ab.hex_b1.Def_OAI_Analysis_C0Absorption_Norm
import Definitions.hex_0d.hex_fd.Def_OAI_Analysis_C0Absorption_Completion
import Definitions.hex_33.hex_13.Def_OAI_Analysis_C0Absorption_Signs
import Definitions.hex_61.hex_56.Def_OAI_Analysis_C0Absorption_Lists
import Definitions.hex_47.hex_a2.Def_OAI_Analysis_C0Absorption_Pairings
import Definitions.hex_86.hex_6d.Def_OAI_Analysis_C0Absorption_Localization
import Definitions.hex_d3.hex_aa.Def_OAI_Analysis_C0Absorption_Coordinates
import Definitions.hex_df.hex_79.Def_OAI_Analysis_C0Absorption_Triangular
import Definitions.hex_64.hex_1f.Def_OAI_Analysis_C0Absorption_Tests
import Definitions.hex_64.hex_71.Def_OAI_Analysis_C0Absorption_Duality
import Definitions.hex_22.hex_51.Def_OAI_Analysis_C0Absorption_Selection
import Definitions.hex_78.hex_64.Def_OAI_Analysis_C0Absorption_Supports
import Definitions.hex_f0.hex_f4.Def_OAI_Analysis_C0Absorption_Operations
import Definitions.hex_72.hex_62.Def_OAI_Analysis_C0Absorption_Detection
import Definitions.hex_15.hex_db.Def_OAI_Analysis_C0Absorption_Grid
import Definitions.hex_62.hex_4a.Def_OAI_Analysis_C0Absorption_Weights
import Definitions.hex_b8.hex_4d.Def_OAI_Analysis_C0Absorption_Angles
import Definitions.hex_5b.hex_f9.Def_OAI_Analysis_C0Absorption_Blocks
import Definitions.hex_d7.hex_8c.Def_OAI_Analysis_C0Absorption_Correction
import Definitions.hex_21.hex_88.Def_OAI_Analysis_C0Absorption_Frozen
import Definitions.hex_e6.hex_0a.Def_OAI_Analysis_C0Absorption_Tags
import Definitions.hex_f0.hex_92.Def_OAI_Analysis_C0Absorption_Operators
import Definitions.hex_ab.hex_ab.Def_OAI_Analysis_C0Absorption_Shift
import Definitions.hex_49.hex_da.Def_OAI_Analysis_C0Absorption_Space
import Definitions.hex_b9.hex_2f.Def_OAI_Analysis_C0Absorption_Finite
import Definitions.hex_b1.hex_d3.Def_OAI_Analysis_C0Absorption_FiniteShift

open OAI OAI.C0Absorption
open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty
open NormedSpace
open Set Filter Topology NormedSpace
open scoped NNReal BigOperators

theorem OAI.C0Absorption.diagonal_neighborhood {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup G] (q : X → Y) {x : X} (hq : ContinuousAt q x)
    (A : Y × Y → G) (g : G) (hA : Tendsto A (nhds (q x,q x)) (nhds g))
    {ε : ℝ} (hε : 0<ε) :
    ∃ s : Set X, s∈nhds x ∧ ∀ y∈s, ∀ z∈s, ‖A (q y,q z)-g‖<ε := by sorry
