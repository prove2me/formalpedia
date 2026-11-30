-- Prove2me | Theorems.hex_80.hex_4c.Thm_GroundTheory_PAdicHodge_ExtRobba_span_gammaPi_pow_eq
-- name    : GroundTheory.PAdicHodge.ExtRobba.span_gammaPi_pow_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:09:39.73431+00:00
-- url     : https://prove2.me/theorems/804c3f1e-9603-557e-9ae9-fd336f3cd75a
-- title:
--   Ext Robba: span gamma Pi pow eq
-- statement:
--   The Ext Robba construction uses the span gamma Pi pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L275-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L275-L279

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

theorem GroundTheory.PAdicHodge.ExtRobba.span_gammaPi_pow_eq (m : ℕ) :
    span {gammaPi p ι ϖ ^ (ramIdx p hϖ * m)} = span {(p : Gamma p ι) ^ m} := by sorry
