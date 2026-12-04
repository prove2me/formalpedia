-- Prove2me | Theorems.hex_89.hex_e5.Thm_GlobalTheory_NormalCore_UnipMove_ebox_zero_add_small
-- name    : GlobalTheory.NormalCore.UnipMove.ebox_zero_add_small
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:56:16.988428+00:00
-- url     : https://prove2.me/theorems/89e5c02c-2d83-59a3-a06e-b27b217cd393
-- title:
--   Unip Move: ebox zero add small
-- statement:
--   The Unip Move construction uses the ebox zero add small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L47-L50

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.UnipMove.ebox_zero_add_small {m l : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ) {N : ℕ} {r : Fin m → Fin l → ℕ}
    (hr : ∀ i j, N ≤ r i j ∧ r i j ≤ N + 1) {X M : Matrix (Fin m) (Fin l) k} (hX : X ∈ ebox ϖ 0 r)
    (hM : ∀ i j, valuation k (M i j) ≤ valuation k ((ϖ ^ (N + 1) : kˣ) : k)) : X + M ∈ ebox ϖ 0 r := by sorry
