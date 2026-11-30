-- Prove2me | Theorems.hex_c4.hex_91.Thm_GlobalTheory_perfLevelOp_frobenius
-- name    : GlobalTheory.perfLevelOp_frobenius
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T23:14:19.223193+00:00
-- url     : https://prove2.me/theorems/c491f456-fe4d-4ee5-a834-c4181009e8a2
-- title:
--   Global Theory: perf Level Op frobenius
-- statement:
--   The Global Theory construction uses the perf Level Op frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionExistsUniqueSubMatrixFrobeniusEq.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionExistsUniqueSubMatrixFrobeniusEq.lean#L58-L69

import Mathlib
import Definitions.hex_34.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectionExistsUniqueSubMatrixFrobeniusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix

theorem GlobalTheory.perfLevelOp_frobenius (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p]
    {ι : Type} [Fintype ι] (Q : Matrix ι ι (Perfection S p)) (n : ℕ) (w : ι → S) :
    (fun i => frobenius S p ((w - perfLevelOp p S Q (n + 1) w) i))
      = (fun i => frobenius S p (w i)) - perfLevelOp p S Q n (fun i => frobenius S p (w i)) := by sorry
