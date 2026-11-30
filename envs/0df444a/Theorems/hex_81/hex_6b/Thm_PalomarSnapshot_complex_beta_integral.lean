-- Prove2me | Theorems.hex_81.hex_6b.Thm_PalomarSnapshot_complex_beta_integral
-- name    : PalomarSnapshot.complex_beta_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:38:42.184196+00:00
-- url     : https://prove2.me/theorems/816beb50-224d-59db-9390-9f27042bab7c
-- title:
--   Palomar Snapshot: complex beta integral
-- statement:
--   Absolutely convergent multivariate beta integral; each parameter has positive real part.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L105-L108
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L105-L108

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

theorem PalomarSnapshot.complex_beta_integral {b : ι → ℂ} (hb : ∀ i, 0 < (b i).re) :
    (∏ i, Gamma (b i)) / Gamma (∑ i, b i) =
      ∫ u in simplex, ∏ i, (u i : ℂ) ^ (b i - 1) ∂simplexMeasure := by sorry
