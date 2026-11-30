-- Prove2me | Theorems.hex_4d.hex_8c.Thm_GroundTheory_PAdicHodge_ExtRobba_coeff_eq_of_sub_mem
-- name    : GroundTheory.PAdicHodge.ExtRobba.coeff_eq_of_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:47.074851+00:00
-- url     : https://prove2.me/theorems/4d8c5ca8-45bc-44a1-ad91-4517b44906e4
-- title:
--   Ext Robba: coeff eq of sub mem
-- statement:
--   The Ext Robba construction uses the coeff eq of sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L50-L52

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
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
variable [CharP L p] [PerfectRing L p]

theorem GroundTheory.PAdicHodge.ExtRobba.coeff_eq_of_sub_mem {a b : WittVector p L} {m : ℕ}
    (h : a - b ∈ span {(p : WittVector p L) ^ m}) {i : ℕ} (hi : i < m) : a.coeff i = b.coeff i := by sorry
