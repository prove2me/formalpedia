-- Prove2me | Theorems.hex_78.hex_28.Thm_GlobalTheory_ScaleBoxPre_entry_scale
-- name    : GlobalTheory.ScaleBoxPre.entry_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:57:36.167681+00:00
-- url     : https://prove2.me/theorems/7828155f-89ea-5051-851c-50154a44677b
-- title:
--   Scale Box Pre: entry scale
-- statement:
--   The Scale Box Pre construction uses the entry scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L30-L33

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_e8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransform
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
open GlobalTheory GlobalTheory.ScaleBoxPre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ScaleBoxPre.entry_scale {n d : ℕ} (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ) (Y : Matrix (Fin n) (Fin d) k) (i : Fin n)
    (j : Fin d) : (((dgl i₀ ϖ).1)ᵀ * Y * (dgl j₀ ϖ⁻¹).1) i j =
      Function.update (1 : Fin n → k) i₀ (ϖ : k) i * Y i j * Function.update (1 : Fin d → k) j₀ ((ϖ⁻¹ : kˣ) : k) j := by sorry
