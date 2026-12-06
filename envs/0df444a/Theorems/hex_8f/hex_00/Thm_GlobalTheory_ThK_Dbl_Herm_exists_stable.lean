-- Prove2me | Theorems.hex_8f.hex_00.Thm_GlobalTheory_ThK_Dbl_Herm_exists_stable
-- name    : GlobalTheory.ThK.Dbl.Herm.exists_stable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:39:21.598272+00:00
-- url     : https://prove2.me/theorems/8f00956f-d2a0-5892-b21b-21df4fe4c910
-- title:
--   Herm: exists stable
-- statement:
--   The Herm construction uses the exists stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HermRank.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/HermRank.lean#L25-L36

import Definitions.hex_6f.hex_ba.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RankPolData
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_1d.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix Cardinal Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele Dense
open GlobalTheory.ThK.Dbl.Herm

theorem GlobalTheory.ThK.Dbl.Herm.exists_stable {M ι : Type} [AddCommGroup M] [Module ℂ M] [Countable ι] (D : ι → Module.End ℂ M) (G : Submodule ℂ M)
    [FiniteDimensional ℂ G] : ∃ N : Submodule ℂ M, G ≤ N ∧ Module.rank ℂ N ≤ ℵ₀ ∧ ∀ i, ∀ x ∈ N, D i x ∈ N := by sorry
