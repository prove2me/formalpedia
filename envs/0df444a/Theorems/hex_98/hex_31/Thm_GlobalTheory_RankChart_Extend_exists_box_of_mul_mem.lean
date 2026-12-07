-- Prove2me | Theorems.hex_98.hex_31.Thm_GlobalTheory_RankChart_Extend_exists_box_of_mul_mem
-- name    : GlobalTheory.RankChart.Extend.exists_box_of_mul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:55:17.522471+00:00
-- url     : https://prove2.me/theorems/98313147-97e8-5591-8524-901b2c40df6d
-- title:
--   Extend: exists box of mul mem
-- statement:
--   The Extend construction uses the exists box of mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L38-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L38-L80

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_b0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecomposition
import Definitions.hex_72.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRank
import Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentation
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {R T D : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype D] [DecidableEq D]

theorem GlobalTheory.RankChart.Extend.exists_box_of_mul_mem {K : Set (Matrix R D k)} (hK : IsCompact K)
    (hinj : ∀ Y₁ ∈ K, ∀ C : Matrix T R k, C * Y₁ = 0 → C = 0) (b : kˣ) :
    ∃ N : kˣ, ∀ Y₁ ∈ K, ∀ C : Matrix T R k, C * Y₁ ∈ box T D N → C ∈ box T R b := by sorry
