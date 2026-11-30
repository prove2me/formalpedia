-- Prove2me | Theorems.hex_d2.hex_70.Thm_FD1D_V5_parameterizedKernel_irreducible
-- name    : FD1D.V5.parameterizedKernel_irreducible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:42:41.535653+00:00
-- url     : https://prove2.me/theorems/d270face-c1c0-4540-9752-71f986d9bbc1
-- title:
--   V5: parameterized Kernel irreducible
-- statement:
--   The V5 construction uses the parameterized Kernel irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L123-L129
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L123-L129

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}

theorem FD1D.V5.parameterizedKernel_irreducible
    {m : ℕ} (hm : 1 ≤ m) :
    (parameterizedKernel m hm).Irreducible := by sorry
