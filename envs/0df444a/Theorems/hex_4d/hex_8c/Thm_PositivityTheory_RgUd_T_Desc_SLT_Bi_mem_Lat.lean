-- Prove2me | Theorems.hex_4d.hex_8c.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_mem_Lat
-- name    : PositivityTheory.RgUd.T.Desc.SLT.Bi.mem_Lat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:37:38.603748+00:00
-- url     : https://prove2.me/theorems/4d8c7d21-0153-5060-aed9-5b06929fd39d
-- title:
--   Bi: mem Lat
-- statement:
--   The Bi construction uses the mem Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L34-L35

import Definitions.hex_b0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_OpenSlice
import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.SLT.Bi.mem_Lat {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {m : ℕ} {x : Matrix (Fin n) (Fin n) k} :
    x ∈ Lat Z m ↔ x ∈ Bz Z ∧ ∀ i j, valuation k (x i j) ≤ valuation k (pi k) ^ m := by sorry
