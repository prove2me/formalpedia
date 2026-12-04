-- Prove2me | Theorems.hex_9a.hex_59.Thm_GlobalTheory_NormalCore_Normalize_bdd_sub
-- name    : GlobalTheory.NormalCore.Normalize.bdd_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:57:47.603394+00:00
-- url     : https://prove2.me/theorems/9a5939cd-f042-5a97-888c-46e1679c0415
-- title:
--   Normalize: bdd sub
-- statement:
--   The Normalize construction uses the bdd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L20-L21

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

theorem GlobalTheory.NormalCore.Normalize.bdd_sub {A B : Type} {c : ValueGroupWithZero k} {X Y : Matrix A B k} (hX : Bdd c X) (hY : Bdd c Y) :
    Bdd c (X - Y) := by sorry
