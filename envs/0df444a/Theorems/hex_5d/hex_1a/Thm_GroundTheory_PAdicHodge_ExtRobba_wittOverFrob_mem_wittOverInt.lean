-- Prove2me | Theorems.hex_5d.hex_1a.Thm_GroundTheory_PAdicHodge_ExtRobba_wittOverFrob_mem_wittOverInt
-- name    : GroundTheory.PAdicHodge.ExtRobba.wittOverFrob_mem_wittOverInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:31:15.292977+00:00
-- url     : https://prove2.me/theorems/5d1aff05-8c44-4213-b317-bccb385219f8
-- title:
--   Ext Robba: witt Over Frob mem witt Over Int
-- statement:
--   The Ext Robba construction uses the witt Over Frob mem witt Over Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L495-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L495-L500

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

theorem GroundTheory.PAdicHodge.ExtRobba.wittOverFrob_mem_wittOverInt (a : ℕ) {w : WittOver p ι} (hw : w ∈ wittOverInt p ι) :
    wittOverFrob p ι a w ∈ wittOverInt p ι := by sorry
