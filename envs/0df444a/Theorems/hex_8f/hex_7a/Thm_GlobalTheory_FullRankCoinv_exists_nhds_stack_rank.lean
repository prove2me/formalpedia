-- Prove2me | Theorems.hex_8f.hex_7a.Thm_GlobalTheory_FullRankCoinv_exists_nhds_stack_rank
-- name    : GlobalTheory.FullRankCoinv.exists_nhds_stack_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:55:03.717243+00:00
-- url     : https://prove2.me/theorems/8f7a7783-7895-509f-b42f-68e9200b02b0
-- title:
--   Full Rank Coinv: exists nhds stack rank
-- statement:
--   The Full Rank Coinv construction uses the exists nhds stack rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankExtensionIntegralExists.lean#L77-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankExtensionIntegralExists.lean#L77-L102

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRankGe
import Definitions.hex_99.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartitionOfUnity
import Definitions.hex_4b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsBicharPairing
import Definitions.hex_8b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankExtensionIntegralExists
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv
variable {k : Type} [Field k]
variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.exists_nhds_stack_rank {ρ e d : ℕ} (h : ρ + e ≤ d) (Y₀ : Matrix (Fin ρ) (Fin d) k) (hY : Y₀.rank = ρ) :
    ∃ U : Set (Matrix (Fin ρ) (Fin d) k), IsOpen U ∧ Y₀ ∈ U ∧ ∃ V : Set (Matrix (Fin e) (Fin d) k),
      IsOpen V ∧ IsClosed V ∧ IsCompact V ∧ V.Nonempty ∧
      ∀ Y ∈ U, ∀ Z ∈ V, ρ + e ≤ ((Matrix.fromRows Y Z).submatrix finSumFinEquiv.symm id).rank := by sorry
