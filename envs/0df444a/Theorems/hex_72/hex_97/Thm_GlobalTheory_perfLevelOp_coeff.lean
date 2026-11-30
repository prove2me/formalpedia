-- Prove2me | Theorems.hex_72.hex_97.Thm_GlobalTheory_perfLevelOp_coeff
-- name    : GlobalTheory.perfLevelOp_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T23:14:02.136421+00:00
-- url     : https://prove2.me/theorems/7297937a-facd-4922-bd04-988388804ee0
-- title:
--   Global Theory: perf Level Op coeff
-- statement:
--   The Global Theory construction uses the perf Level Op coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionExistsUniqueSubMatrixFrobeniusEq.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PerfectionExistsUniqueSubMatrixFrobeniusEq.lean#L43-L56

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

theorem GlobalTheory.perfLevelOp_coeff (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p]
    {ι : Type} [Fintype ι] (Q : Matrix ι ι (Perfection S p)) (n : ℕ) (x : ι → Perfection S p) :
    (fun i => Perfection.coeff S p n ((x - Q.mulVec (fun k => frobenius (Perfection S p) p (x k))) i))
      = (fun i => Perfection.coeff S p n (x i))
        - perfLevelOp p S Q n (fun i => Perfection.coeff S p n (x i)) := by sorry
