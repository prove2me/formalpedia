-- Prove2me | Theorems.hex_54.hex_bb.Thm_PalomarSnapshot_r_euler_poisson
-- name    : PalomarSnapshot.r_euler_poisson
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:31.873781+00:00
-- url     : https://prove2.me/theorems/54bbfa7f-1ac6-5ba6-ae28-db465c680fb9
-- title:
--   Palomar Snapshot: r euler poisson
-- statement:
--   Euler–Poisson on the full slit domain, including repeated indices and coincident nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L165-L168
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L165-L168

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

theorem PalomarSnapshot.r_euler_poisson (t : ℂ) (b : ι → ℂ) {z : ι → ℂ} (hz : ∀ i, z i ∈ slitPlane) (i j : ι) :
    (z i - z j) * coordDeriv i (coordDeriv j (regR t b)) z +
      b i * coordDeriv j (regR t b) z - b j * coordDeriv i (regR t b) z = 0 := by sorry
