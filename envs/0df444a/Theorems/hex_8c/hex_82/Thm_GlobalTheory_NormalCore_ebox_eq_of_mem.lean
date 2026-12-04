-- Prove2me | Theorems.hex_8c.hex_82.Thm_GlobalTheory_NormalCore_ebox_eq_of_mem
-- name    : GlobalTheory.NormalCore.ebox_eq_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:21:54.025657+00:00
-- url     : https://prove2.me/theorems/8c8204a8-6aed-53c4-8580-133245af642e
-- title:
--   Normal Core: ebox eq of mem
-- statement:
--   The Normal Core construction uses the ebox eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L19-L26

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.ebox_eq_of_mem {A D : Type} {ϖ : kˣ} {C X : Matrix A D k} {r : A → D → ℕ} (hX : X ∈ ebox ϖ C r) :
    ebox ϖ X r = ebox ϖ C r := by sorry
