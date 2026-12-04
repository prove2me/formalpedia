-- Prove2me | Theorems.hex_83.hex_8e.Thm_GlobalTheory_NormalCore_Normalize_bdd_mul
-- name    : GlobalTheory.NormalCore.Normalize.bdd_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:58:32.784109+00:00
-- url     : https://prove2.me/theorems/838ea75c-6de1-5c70-b984-0bc1f0b19a8a
-- title:
--   Normalize: bdd mul
-- statement:
--   The Normalize construction uses the bdd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L13-L15

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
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
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.Normalize.bdd_mul {A B C : Type} [Fintype B] {c c' : ValueGroupWithZero k} {X : Matrix A B k} {Y : Matrix B C k}
    (hX : Bdd c X) (hY : Bdd c' Y) : Bdd (c * c') (X * Y) := by sorry
