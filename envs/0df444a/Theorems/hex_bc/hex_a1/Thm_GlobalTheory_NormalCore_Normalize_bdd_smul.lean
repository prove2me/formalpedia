-- Prove2me | Theorems.hex_bc.hex_a1.Thm_GlobalTheory_NormalCore_Normalize_bdd_smul
-- name    : GlobalTheory.NormalCore.Normalize.bdd_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:58:29.705397+00:00
-- url     : https://prove2.me/theorems/bca15d39-67ad-50d8-b3da-10cb72654f82
-- title:
--   Normalize: bdd smul
-- statement:
--   The Normalize construction uses the bdd smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L72-L74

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

theorem GlobalTheory.NormalCore.Normalize.bdd_smul {k : Type} [Field k] [ValuativeRel k] {A B : Type} {c : ValueGroupWithZero k} {X : Matrix A B k} (hX : Bdd c X)
    {a : k} (ha : valuation k a ≤ 1) : Bdd c (a • X) := by sorry
