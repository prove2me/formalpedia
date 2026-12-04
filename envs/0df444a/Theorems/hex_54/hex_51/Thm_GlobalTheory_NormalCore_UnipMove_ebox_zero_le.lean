-- Prove2me | Theorems.hex_54.hex_51.Thm_GlobalTheory_NormalCore_UnipMove_ebox_zero_le
-- name    : GlobalTheory.NormalCore.UnipMove.ebox_zero_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:55:11.171482+00:00
-- url     : https://prove2.me/theorems/54519b8c-ca6b-599c-80e8-a7ae6177eb9c
-- title:
--   Unip Move: ebox zero le
-- statement:
--   The Unip Move construction uses the ebox zero le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L52-L55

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

theorem GlobalTheory.NormalCore.UnipMove.ebox_zero_le {m l : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ) {N : ℕ} {r : Fin m → Fin l → ℕ}
    (hr : ∀ i j, N ≤ r i j ∧ r i j ≤ N + 1) {X : Matrix (Fin m) (Fin l) k} (hX : X ∈ ebox ϖ 0 r) (i : Fin m)
    (j : Fin l) : valuation k (X i j) ≤ valuation k ((ϖ ^ N : kˣ) : k) := by sorry
