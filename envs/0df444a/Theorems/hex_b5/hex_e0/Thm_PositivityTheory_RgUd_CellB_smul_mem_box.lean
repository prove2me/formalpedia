-- Prove2me | Theorems.hex_b5.hex_e0.Thm_PositivityTheory_RgUd_CellB_smul_mem_box
-- name    : PositivityTheory.RgUd.CellB.smul_mem_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:00:01.751195+00:00
-- url     : https://prove2.me/theorems/b5e0ffc0-2b86-50e0-981c-6cd7c30e6a62
-- title:
--   Cell B: smul mem box
-- statement:
--   The Cell B construction uses the smul mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellBlockShapes/IsBlockShapeOneAdd.lean#L176-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellBlockShapes/IsBlockShapeOneAdd.lean#L176-L182

import Mathlib
import Definitions.hex_a8.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_DistribHaarCharPi
import Definitions.hex_31.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_IsBlockShapeOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SmGL ValuativeRel
open scoped Pointwise
noncomputable section
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellB
variable {k : Type} [Field k]
variable {r m : ℕ}
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.CellB.smul_mem_box {ι : Type} {γ : ValueGroupWithZero k} (z : kˣ) (hz : valuation k (z : k) ≤ 1) {Y : ι → k}
    (hY : Y ∈ box ι γ) : z • Y ∈ box ι γ := by sorry
