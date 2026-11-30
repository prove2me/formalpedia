-- Prove2me | Theorems.hex_7e.hex_1a.Thm_PalomarSnapshot_r_euler
-- name    : PalomarSnapshot.r_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:19.884873+00:00
-- url     : https://prove2.me/theorems/7e1a5901-8a90-5828-9b93-940889c037c3
-- title:
--   Palomar Snapshot: r euler
-- statement:
--   Carlson 6.8-3: Euler inversion on all slit-plane nodes and all complex parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L160-L162
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L160-L162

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

theorem PalomarSnapshot.r_euler (t : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : ∀ i, z i ∈ slitPlane) :
    regR t b z = (∏ i, z i ^ (-b i)) * regR (-(∑ i, b i) - t) b (fun i => (z i)⁻¹) := by sorry
