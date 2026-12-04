-- Prove2me | Theorems.hex_b9.hex_a0.Thm_GlobalTheory_FullRankCoinv_exists_stack_rank_eq
-- name    : GlobalTheory.FullRankCoinv.exists_stack_rank_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:55:13.080791+00:00
-- url     : https://prove2.me/theorems/b9a04457-d595-5e23-bce4-b88dacfc5b63
-- title:
--   Full Rank Coinv: exists stack rank eq
-- statement:
--   The Full Rank Coinv construction uses the exists stack rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankExtensionIntegralExists.lean#L32-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankExtensionIntegralExists.lean#L32-L64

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

theorem GlobalTheory.FullRankCoinv.exists_stack_rank_eq {ρ e d : ℕ} (h : ρ + e ≤ d) (Y₁ : Matrix (Fin ρ) (Fin d) k) (hY : Y₁.rank = ρ) :
    ∃ Y₂ : Matrix (Fin e) (Fin d) k, ((Matrix.fromRows Y₁ Y₂).submatrix finSumFinEquiv.symm id).rank = ρ + e := by sorry
