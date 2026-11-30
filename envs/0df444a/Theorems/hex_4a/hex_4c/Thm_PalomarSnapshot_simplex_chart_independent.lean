-- Prove2me | Theorems.hex_4a.hex_4c.Thm_PalomarSnapshot_simplex_chart_independent
-- name    : PalomarSnapshot.simplex_chart_independent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:45:23.258476+00:00
-- url     : https://prove2.me/theorems/4a4c0c1e-1595-499f-a543-daf8681340e6
-- title:
--   Palomar Snapshot: simplex chart independent
-- statement:
--   Every omitted-coordinate chart defines the same ambient measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L94-L96
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L94-L96

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]

theorem PalomarSnapshot.simplex_chart_independent [Nonempty ι] (i : ι) :
    simplexMeasure (ι := ι) = Measure.map (chart i) volume := by sorry
