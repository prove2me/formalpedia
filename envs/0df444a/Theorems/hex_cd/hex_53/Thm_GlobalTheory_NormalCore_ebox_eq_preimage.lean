-- Prove2me | Theorems.hex_cd.hex_53.Thm_GlobalTheory_NormalCore_ebox_eq_preimage
-- name    : GlobalTheory.NormalCore.ebox_eq_preimage
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:58:04.564655+00:00
-- url     : https://prove2.me/theorems/cd534da3-7a08-5894-9c7f-8229281ab4d1
-- title:
--   Normal Core: ebox eq preimage
-- statement:
--   The Normal Core construction uses the ebox eq preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopen.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopen.lean#L9-L17

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
open GlobalTheory GlobalTheory.NormalCore

theorem GlobalTheory.NormalCore.ebox_eq_preimage {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {A D : Type} (ϖ : kˣ) (C : Matrix A D k) (r : A → D → ℕ) :
    ebox ϖ C r = (fun X : Matrix A D k => Matrix.of fun i j => (((ϖ ^ r i j)⁻¹ : kˣ) : k) * (X i j - C i j)) ⁻¹'
      {Y | ∀ i j, Y i j ∈ 𝒪[k]} := by sorry
