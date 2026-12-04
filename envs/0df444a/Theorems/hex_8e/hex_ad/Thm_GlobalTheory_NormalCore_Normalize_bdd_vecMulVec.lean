-- Prove2me | Theorems.hex_8e.hex_ad.Thm_GlobalTheory_NormalCore_Normalize_bdd_vecMulVec
-- name    : GlobalTheory.NormalCore.Normalize.bdd_vecMulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:58:39.527597+00:00
-- url     : https://prove2.me/theorems/8eadadbd-5684-55c7-b2dc-38a480641d96
-- title:
--   Normalize: bdd vec Mul Vec
-- statement:
--   The Normalize construction uses the bdd vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L29-L31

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

theorem GlobalTheory.NormalCore.Normalize.bdd_vecMulVec {A B : Type} {c c' : ValueGroupWithZero k} {a : A → k} {b : B → k}
    (ha : ∀ i, valuation k (a i) ≤ c) (hb : ∀ j, valuation k (b j) ≤ c') : Bdd (c * c') (vecMulVec a b) := by sorry
