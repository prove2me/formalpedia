-- Prove2me | Theorems.hex_af.hex_37.Thm_GroundTheory_PAdicHodge_ExtRobba_exists_mem_gammaInt_eq_gammaPi_mul
-- name    : GroundTheory.PAdicHodge.ExtRobba.exists_mem_gammaInt_eq_gammaPi_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:47:38.400097+00:00
-- url     : https://prove2.me/theorems/af37a94a-0f86-425b-a87b-3bb3e35498e0
-- title:
--   Ext Robba: exists mem gamma Int eq gamma Pi mul
-- statement:
--   The Ext Robba construction uses the exists mem gamma Int eq gamma Pi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L371-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L371-L375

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

theorem GroundTheory.PAdicHodge.ExtRobba.exists_mem_gammaInt_eq_gammaPi_mul (hι : ∀ a, ‖ι a‖ ≤ 1) {x : Gamma p ι}
    (hx : x ∈ gammaInt p ι) (h0 : gammaRed p ι x = 0) :
    ∃ y ∈ gammaInt p ι, x = gammaPi p ι ϖ * y := by sorry
