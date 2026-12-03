-- Prove2me | Theorems.hex_49.hex_60.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_gammaInt_of_forall
-- name    : GroundTheory.PAdicHodge.ExtRobba.mem_gammaInt_of_forall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:16:41.105388+00:00
-- url     : https://prove2.me/theorems/49602c7d-6353-5922-8dcf-746ce0e3d429
-- title:
--   Ext Robba: mem gamma Int of forall
-- statement:
--   The Ext Robba construction uses the mem gamma Int of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L454-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L454-L465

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

theorem GroundTheory.PAdicHodge.ExtRobba.mem_gammaInt_of_forall (hι : ∀ a, ‖ι a‖ ≤ 1) {x : Gamma p ι}
    (h : ∀ N : ℕ, ∃ y ∈ gammaInt p ι, x - y ∈ span {gammaPi p ι ϖ ^ N}) : x ∈ gammaInt p ι := by sorry
