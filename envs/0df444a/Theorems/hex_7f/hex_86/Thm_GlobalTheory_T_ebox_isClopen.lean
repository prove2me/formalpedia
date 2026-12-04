-- Prove2me | Theorems.hex_7f.hex_86.Thm_GlobalTheory_T_ebox_isClopen
-- name    : GlobalTheory.T.ebox_isClopen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:18:21.449486+00:00
-- url     : https://prove2.me/theorems/7f86330e-385b-5a0d-8b8b-0f57ac201cd4
-- title:
--   T: ebox is Clopen
-- statement:
--   The T construction uses the ebox is Clopen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_da.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ebox_isClopen : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [Fintype D] (ϖ : kˣ) (C : Matrix A D k) (r : A → D → ℕ), IsClopen (ebox ϖ C r) := by sorry
