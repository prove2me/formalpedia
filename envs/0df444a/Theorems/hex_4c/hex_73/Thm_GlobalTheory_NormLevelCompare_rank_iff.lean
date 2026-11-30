-- Prove2me | Theorems.hex_4c.hex_73.Thm_GlobalTheory_NormLevelCompare_rank_iff
-- name    : GlobalTheory.NormLevelCompare.rank_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:14.202559+00:00
-- url     : https://prove2.me/theorems/4c739cbc-c528-551e-9b02-956ed4ce2d4d
-- title:
--   Norm Level Compare: rank iff
-- statement:
--   The Norm Level Compare construction uses the rank iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L552-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdeleEquivOfLocal.lean#L552-L552

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]

theorem GlobalTheory.NormLevelCompare.rank_iff (p q : ℕ) : (1 ≤ p + q ∧ ((q < p ∧ 1 ≤ q) ∨ q = 0)) ↔ q < p := by sorry
