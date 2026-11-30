-- Prove2me | Theorems.hex_71.hex_14.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPhi_tmul
-- name    : GroundTheory.PAdicHodge.ExtRobba.gammaPhi_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:03:21.685395+00:00
-- url     : https://prove2.me/theorems/71141925-756e-43eb-890f-380a50df2028
-- title:
--   Ext Robba: gamma Phi tmul
-- statement:
--   The Ext Robba construction uses the gamma Phi tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L543-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L543-L550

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
variable (a : ℕ) (σ : normInteger K →+* normInteger K)

theorem GroundTheory.PAdicHodge.ExtRobba.gammaPhi_tmul (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) (w : WittOver p ι) (o : normInteger K) :
    gammaPhi p ι a σ hσ (w ⊗ₜ o) = wittOverFrob p ι a w ⊗ₜ[WittVector p (IsLocalRing.ResidueField (normInteger K))] σ o := by sorry
