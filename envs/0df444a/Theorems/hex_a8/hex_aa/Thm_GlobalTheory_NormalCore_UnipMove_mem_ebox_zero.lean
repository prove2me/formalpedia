-- Prove2me | Theorems.hex_a8.hex_aa.Thm_GlobalTheory_NormalCore_UnipMove_mem_ebox_zero
-- name    : GlobalTheory.NormalCore.UnipMove.mem_ebox_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:56:13.740755+00:00
-- url     : https://prove2.me/theorems/a8aa2ee1-1e2a-5e15-90c3-adb6108e62ea
-- title:
--   Unip Move: mem ebox zero
-- statement:
--   The Unip Move construction uses the mem ebox zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L33-L35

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

theorem GlobalTheory.NormalCore.UnipMove.mem_ebox_zero {m l : ℕ} {ϖ : kˣ} {X : Matrix (Fin m) (Fin l) k} {r : Fin m → Fin l → ℕ} :
    X ∈ ebox ϖ 0 r ↔ ∀ i j, valuation k (X i j) ≤ valuation k ((ϖ ^ r i j : kˣ) : k) := by sorry
