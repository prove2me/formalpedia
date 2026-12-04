-- Prove2me | Theorems.hex_5d.hex_b8.Thm_GlobalTheory_NormalCore_UnipMove_rK1_bounds
-- name    : GlobalTheory.NormalCore.UnipMove.rK1_bounds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:57:21.139032+00:00
-- url     : https://prove2.me/theorems/5db87b26-2f0e-5868-a3d5-a12856783d9b
-- title:
--   Unip Move: r K1 bounds
-- statement:
--   The Unip Move construction uses the r K1 bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L130-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L130-L132

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove

theorem GlobalTheory.NormalCore.UnipMove.rK1_bounds {n d : ℕ} (i₀ : Fin n) (j₀ : Fin d) (N : ℕ) :
    ∀ i j, N ≤ baseCellRadiiAtEntry i₀ j₀ N i j ∧ baseCellRadiiAtEntry i₀ j₀ N i j ≤ N + 1 := by sorry
