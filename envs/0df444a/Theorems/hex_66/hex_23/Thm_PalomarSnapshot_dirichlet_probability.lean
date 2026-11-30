-- Prove2me | Theorems.hex_66.hex_23.Thm_PalomarSnapshot_dirichlet_probability
-- name    : PalomarSnapshot.dirichlet_probability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:38:56.161549+00:00
-- url     : https://prove2.me/theorems/662301da-35c4-5ea3-aed5-731f36dd4115
-- title:
--   Palomar Snapshot: dirichlet probability
-- statement:
--   Positive real parameters on a nonempty simplex define a probability measure.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L111-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L111-L113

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

theorem PalomarSnapshot.dirichlet_probability [Nonempty ι] {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    IsProbabilityMeasure (realDirichlet b) := by sorry
