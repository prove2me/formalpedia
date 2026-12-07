-- Prove2me | Theorems.hex_c4.hex_34.Thm_PositivityTheory_RgUd_CellB_isCompact_box
-- name    : PositivityTheory.RgUd.CellB.isCompact_box
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:02:30.932892+00:00
-- url     : https://prove2.me/theorems/c43498ef-9837-53cd-97da-e89a832b959a
-- title:
--   Cell B: is Compact box
-- statement:
--   The Cell B construction uses the is Compact box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellBlockShapes/IsBlockShapeOneAdd.lean#L157-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellBlockShapes/IsBlockShapeOneAdd.lean#L157-L163

import Mathlib
import Definitions.hex_a8.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_DistribHaarCharPi
import Definitions.hex_31.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_IsBlockShapeOneAdd
import Theorems.hex_26.hex_89.Thm_GlobalTheory_IdeleCovolume_isCompact_box
import Theorems.hex_65.hex_5c.Thm_GroundTheory_Automorphic_Measures_isCompact_box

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

theorem PositivityTheory.RgUd.CellB.isCompact_box (ι : Type) [Fintype ι] (c : kˣ) : IsCompact (box ι (valuation k (c : k)) : Set (ι → k)) := by sorry
