-- Prove2me | Theorems.hex_5b.hex_a4.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_exists_shift
-- name    : PositivityTheory.RgUd.T.Desc.SLT.Bi.exists_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:39:17.971673+00:00
-- url     : https://prove2.me/theorems/5ba41560-25af-531e-99f8-dd15fcd75062
-- title:
--   Bi: exists shift
-- statement:
--   The Bi construction uses the exists shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L125-L133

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

theorem PositivityTheory.RgUd.T.Desc.SLT.Bi.exists_shift (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (g : GL (Fin n) k) (hg : g ∈ Gz Z) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ j : ℕ, ∀ x ∈ Lat Z (j + c), conjA g x ∈ Lat Z j ∧ conjA g⁻¹ x ∈ Lat Z j := by sorry
