-- Prove2me | Theorems.hex_92.hex_5d.Thm_GroundTheory_PAdicHodge_ExtRobba_natCast_eq_tmul_left
-- name    : GroundTheory.PAdicHodge.ExtRobba.natCast_eq_tmul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:31:43.973935+00:00
-- url     : https://prove2.me/theorems/925d336c-0dbe-44d1-b2bd-13e7eea5cd06
-- title:
--   Ext Robba: nat Cast eq tmul left
-- statement:
--   The Ext Robba construction uses the nat Cast eq tmul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L148-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L148-L151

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

theorem GroundTheory.PAdicHodge.ExtRobba.natCast_eq_tmul_left (n : ℕ) : (n : Gamma p ι) = (n : WittOver p ι) ⊗ₜ (1 : normInteger K) := by sorry
