-- Prove2me | Theorems.hex_bf.hex_02.Thm_GlobalTheory_RankChart_Extend_exists_sb_extension
-- name    : GlobalTheory.RankChart.Extend.exists_sb_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:56:28.776187+00:00
-- url     : https://prove2.me/theorems/bf02ee6d-d34a-5877-a172-514bf37d1b59
-- title:
--   Extend: exists sb extension
-- statement:
--   The Extend construction uses the exists sb extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L105-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L105-L205

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_b0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecomposition
import Definitions.hex_72.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRank
import Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentation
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
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
open GlobalTheory GlobalTheory.RankChart GlobalTheory.RankChart.Extend
open ValuativeRel GlobalTheory.LocMod.Inhab

theorem GlobalTheory.RankChart.Extend.exists_sb_extension : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ρ d : ℕ) (T : Type) [Fintype T] [DecidableEq T] (b : kˣ), ∀ θ ∈ fullRk k ρ d,
    ∃ Θ ∈ SB (Matrix (Fin ρ ⊕ T) (Fin d) k), ∀ Y : Matrix (Fin ρ ⊕ T) (Fin d) k, Y.rank ≤ ρ →
      Θ Y = Set.indicator {Z : Matrix (Fin ρ ⊕ T) (Fin d) k | ∃ C ∈ GlobalTheory.LocMod.Inhab.box T (Fin ρ) b, Z.toRows₂ = C * Z.toRows₁}
        (fun Z => θ Z.toRows₁) Y := by sorry
