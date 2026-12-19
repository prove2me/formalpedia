-- Prove2me | Theorems.hex_bd.hex_af.Thm_GlobalTheory_SmallMat_sm_zero
-- name    : GlobalTheory.SmallMat.sm_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T11:05:33.109698+00:00
-- url     : https://prove2.me/theorems/bdaf4bbd-6a93-5dee-be6a-f7319470a832
-- title:
--   Small Mat: sm zero
-- statement:
--   The Small Mat construction uses the sm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormNatCastLeOne.lean#L28-L28

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormNatCastLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual
open scoped Matrix
open GlobalTheory GlobalTheory.SmallMat
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.SmallMat.sm_zero {ε : ℝ} (hε : 0 ≤ ε) : Sm (l := l) ε 0 := by sorry
