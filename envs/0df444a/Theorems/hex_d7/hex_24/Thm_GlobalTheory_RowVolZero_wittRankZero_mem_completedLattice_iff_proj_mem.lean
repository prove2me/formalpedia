-- Prove2me | Theorems.hex_d7.hex_24.Thm_GlobalTheory_RowVolZero_wittRankZero_mem_completedLattice_iff_proj_mem
-- name    : GlobalTheory.RowVolZero.wittRankZero_mem_completedLattice_iff_proj_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:21:53.437945+00:00
-- url     : https://prove2.me/theorems/d724ea6b-6f2f-522a-9ce8-c54831666a74
-- title:
--   Row Vol Zero: witt Rank Zero mem completed Lattice iff proj mem
-- statement:
--   The Row Vol Zero construction uses the witt Rank Zero mem completed Lattice iff proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittRankZeroEmbeddingMemLatticeCongruenceIff.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittRankZeroEmbeddingMemLatticeCongruenceIff.lean#L116-L127

import Mathlib
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthEmb
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittRankZeroEmbeddingMemLatticeCongruenceIff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf GlobalTheory.FunObj GlobalTheory.RowUnf GlobalTheory.RowChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowVolZero

theorem GlobalTheory.RowVolZero.wittRankZero_mem_completedLattice_iff_proj_mem {D : D7} {S S₀ : HSp D} (d : HypDec S S₀ 0) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
    (Λ₀ : Submodule (𝓞 D.host.E) (Fin S₀.rank → D.host.E))
    (hi : ∀ y ∈ Λ₀, d.i₀ *ᵥ y ∈ Λ) (hq : ∀ x ∈ Λ, d.q0 *ᵥ x ∈ Λ₀) (x : Fin S.rank → Lev.EAf D) :
    x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ ↔
      d.q0.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) *ᵥ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ₀ := by sorry
