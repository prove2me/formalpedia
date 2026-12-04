-- Prove2me | Theorems.hex_5f.hex_6c.Thm_PositivityTheory_UdReth2_univ_map_speh_segments_centred
-- name    : PositivityTheory.UdReth2.univ_map_speh_segments_centred
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:43:14.133486+00:00
-- url     : https://prove2.me/theorems/5f6c042e-5543-5665-8ffc-29624172a4c4
-- title:
--   Ud Reth2: univ map speh segments centred
-- statement:
--   The Ud Reth2 construction uses the univ map speh segments centred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/PiTensorProductMapSurjective.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/PiTensorProductMapSurjective.lean#L49-L62

import Mathlib
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_b4.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_PiTensorProductMapSurjective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open PositivityTheory PositivityTheory.UdReth2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.UdReth2.univ_map_speh_segments_centred (d m : ℕ) (Δ : Fin m → Segment k) :
    Finset.univ.val.map (fun p : Fin (d * m) => (Δ (finProdFinEquiv.symm p).2).nu
      ((((d : ℝ) - 1) / 2 - ((finProdFinEquiv.symm p).1 : ℕ) : ℝ) : ℂ)) = ↑((List.range d).flatMap fun i : ℕ =>
        (List.ofFn Δ).map fun Γ => Γ.nu ((((d : ℝ) - 1) / 2 - i : ℝ) : ℂ)) := by sorry
