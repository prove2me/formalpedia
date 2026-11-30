-- Prove2me | Theorems.hex_c5.hex_2c.Thm_GlobalTheory_FiltrationEquivalenceRelation_Hw_sub
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Hw.sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:37:58.648955+00:00
-- url     : https://prove2.me/theorems/c52c5f51-b182-4658-8193-02cf3a4bd546
-- title:
--   Hw: sub
-- statement:
--   The Hw construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L231-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L231-L233

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.Hw.sub {ν : Ix p q → ℝ} {y z : V} (hy : Hw E ν y) (hz : Hw E ν z) : Hw E ν (y - z) := by sorry
