-- Prove2me | Theorems.hex_98.hex_90.Thm_PalomarSnapshot_l_joint
-- name    : PalomarSnapshot.l_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:45:08.102341+00:00
-- url     : https://prove2.me/theorems/98900769-bb9c-5313-9132-5cc75b11c6e5
-- title:
--   Palomar Snapshot: l joint
-- statement:
--   Carlson 1987, (2.1): L is jointly holomorphic on the same full parameter and slit-node domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L185-L189
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Solution.lean#L185-L189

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

theorem PalomarSnapshot.l_joint :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      regL (p none) (fun i => p (some (.inl i))) (fun i => p (some (.inr i))))
      {p | ∀ i, p (some (.inr i)) ∈ slitPlane} := by sorry
