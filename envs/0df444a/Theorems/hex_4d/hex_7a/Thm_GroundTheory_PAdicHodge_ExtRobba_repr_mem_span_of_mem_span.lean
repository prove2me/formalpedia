-- Prove2me | Theorems.hex_4d.hex_7a.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_mem_span_of_mem_span
-- name    : GroundTheory.PAdicHodge.ExtRobba.repr_mem_span_of_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:09:30.697798+00:00
-- url     : https://prove2.me/theorems/4d7a584c-33c5-5e84-9742-dcb470fc93aa
-- title:
--   Ext Robba: repr mem span of mem span
-- statement:
--   The Ext Robba construction uses the repr mem span of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L288-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L288-L293

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ

theorem GroundTheory.PAdicHodge.ExtRobba.repr_mem_span_of_mem_span {x : Gamma p ι} {m : ℕ}
    (hx : x ∈ span {(p : Gamma p ι) ^ m}) (j : Fin (ramIdx p hϖ)) :
    WittOver.equiv p ι ((gammaBasis p ι hϖ).repr x j) ∈ span {(p : WittVector p L) ^ m} := by sorry
