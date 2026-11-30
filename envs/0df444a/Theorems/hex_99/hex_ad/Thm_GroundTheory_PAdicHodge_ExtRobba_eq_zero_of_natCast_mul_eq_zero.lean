-- Prove2me | Theorems.hex_99.hex_ad.Thm_GroundTheory_PAdicHodge_ExtRobba_eq_zero_of_natCast_mul_eq_zero
-- name    : GroundTheory.PAdicHodge.ExtRobba.eq_zero_of_natCast_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:34:30.227958+00:00
-- url     : https://prove2.me/theorems/99ad8a5c-086a-4d98-a9db-0fd3cc9d610d
-- title:
--   Ext Robba: eq zero of nat Cast mul eq zero
-- statement:
--   The Ext Robba construction uses the eq zero of nat Cast mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L377-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L377-L387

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

theorem GroundTheory.PAdicHodge.ExtRobba.eq_zero_of_natCast_mul_eq_zero {x : Gamma p ι} (hx : (p : Gamma p ι) * x = 0) : x = 0 := by sorry
