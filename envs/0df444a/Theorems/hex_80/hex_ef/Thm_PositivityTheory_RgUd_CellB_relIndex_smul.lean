-- Prove2me | Theorems.hex_80.hex_ef.Thm_PositivityTheory_RgUd_CellB_relIndex_smul
-- name    : PositivityTheory.RgUd.CellB.relIndex_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:40:29.19479+00:00
-- url     : https://prove2.me/theorems/80ef0191-4d66-58b8-91ae-1e4dc10aefd2
-- title:
--   Cell B: rel Index smul
-- statement:
--   The Cell B construction uses the rel Index smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellBlockShapes/DistribHaarCharPi.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/OpenCellBlockShapes/DistribHaarCharPi.lean#L80-L85

import Mathlib
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_29.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_VolRelIndex
import Definitions.hex_a8.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_DistribHaarCharPi
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil
open scoped NNReal ENNReal Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.CellB.relIndex_smul (ι : Type) [Fintype ι] (S : AddSubgroup (ι → k)) (hc : IsCompact (S : Set (ι → k)))
    (ho : IsOpen (S : Set (ι → k))) (z : kˣ) (hz : ∀ x ∈ S, z • x ∈ S) :
    ((S.map (DistribSMul.toAddMonoidHom (ι → k) z)).relIndex S : ℝ) = (nabs k z)⁻¹ ^ Fintype.card ι := by sorry
