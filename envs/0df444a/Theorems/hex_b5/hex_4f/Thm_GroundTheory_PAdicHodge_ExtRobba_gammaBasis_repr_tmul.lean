-- Prove2me | Theorems.hex_b5.hex_4f.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaBasis_repr_tmul
-- name    : GroundTheory.PAdicHodge.ExtRobba.gammaBasis_repr_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:36:16.968873+00:00
-- url     : https://prove2.me/theorems/b54f9b1d-2912-416c-a47f-cde6705931b5
-- title:
--   Ext Robba: gamma Basis repr tmul
-- statement:
--   The Ext Robba construction uses the gamma Basis repr tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L188-L191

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

theorem GroundTheory.PAdicHodge.ExtRobba.gammaBasis_repr_tmul (w : WittOver p ι) (o : normInteger K) (j : Fin (ramIdx p hϖ)) :
    (gammaBasis p ι hϖ).repr (w ⊗ₜ o) j =
      w * algebraMap _ (WittOver p ι) ((cohenBasis p hϖ).repr o j) := by sorry
