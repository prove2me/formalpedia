-- Prove2me | Theorems.hex_bb.hex_70.Thm_GlobalTheory_ScaleBoxPre_preimage_box_scale_eq_ebox
-- name    : GlobalTheory.ScaleBoxPre.preimage_box_scale_eq_ebox
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:59:25.000985+00:00
-- url     : https://prove2.me/theorems/bb7057bb-1c7d-5112-b2b8-e5dcaf8211cb
-- title:
--   Scale Box Pre: preimage box scale eq ebox
-- statement:
--   The Scale Box Pre construction uses the preimage box scale eq ebox property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L39-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalUniformizerBoxTransform.lean#L39-L76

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

theorem GlobalTheory.ScaleBoxPre.preimage_box_scale_eq_ebox (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ)
    (p₁ p₂ : Matrix (Fin n) (Fin d) k) (N : ℕ) (hN : 1 ≤ N)
    (h₁ : ∀ j, p₁ i₀ j = if j = j₀ then 1 else 0) (h₁' : ∀ i, i ≠ i₀ → p₁ i j₀ = 0) (h₂ : ∀ i, p₂ i j₀ = 0) :
    {Y : Matrix (Fin n) (Fin d) k | ((dgl i₀ ϖ).1)ᵀ * Y * (dgl j₀ ϖ⁻¹).1 ∈ box ϖ p₁ (fun _ => N)} =
        ebox ϖ p₁ (scaledBoxRadiiAtEntry i₀ j₀ N) ∧
      {Y : Matrix (Fin n) (Fin d) k | Y * (dgl j₀ ϖ⁻¹).1 ∈ box ϖ p₂ (fun _ => N)} = ebox ϖ p₂ (baseCellRadiiAtColumn j₀ N) := by sorry
