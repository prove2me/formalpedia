-- Prove2me | Theorems.hex_8b.hex_a9.Thm_GlobalTheory_ScaleBoxPre_entry_scale_right
-- name    : GlobalTheory.ScaleBoxPre.entry_scale_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:58:58.366265+00:00
-- url     : https://prove2.me/theorems/8ba9ba5b-cb8a-5e84-b4f0-fb57833ef1e6
-- title:
--   Scale Box Pre: entry scale right
-- statement:
--   The Scale Box Pre construction uses the entry scale right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L35-L37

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

theorem GlobalTheory.ScaleBoxPre.entry_scale_right {n d : ℕ} (j₀ : Fin d) (ϖ : kˣ) (Y : Matrix (Fin n) (Fin d) k) (i : Fin n)
    (j : Fin d) : (Y * (dgl j₀ ϖ⁻¹).1) i j = Y i j * Function.update (1 : Fin d → k) j₀ ((ϖ⁻¹ : kˣ) : k) j := by sorry
