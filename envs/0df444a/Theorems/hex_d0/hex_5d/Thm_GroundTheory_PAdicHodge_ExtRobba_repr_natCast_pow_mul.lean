-- Prove2me | Theorems.hex_d0.hex_5d.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_natCast_pow_mul
-- name    : GroundTheory.PAdicHodge.ExtRobba.repr_natCast_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:02:17.446813+00:00
-- url     : https://prove2.me/theorems/d05d013c-ba3d-4dc0-bff0-39c15755bf64
-- title:
--   Ext Robba: repr nat Cast pow mul
-- statement:
--   The Ext Robba construction uses the repr nat Cast pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L281-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L281-L286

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

theorem GroundTheory.PAdicHodge.ExtRobba.repr_natCast_pow_mul (m : ℕ) (z : Gamma p ι) (j : Fin (ramIdx p hϖ)) :
    (gammaBasis p ι hϖ).repr ((p : Gamma p ι) ^ m * z) j =
      (p : WittOver p ι) ^ m * (gammaBasis p ι hϖ).repr z j := by sorry
