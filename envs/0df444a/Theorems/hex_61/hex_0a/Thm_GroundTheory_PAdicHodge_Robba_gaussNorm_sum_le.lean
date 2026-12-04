-- Prove2me | Theorems.hex_61.hex_0a.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_sum_le
-- name    : GroundTheory.PAdicHodge.Robba.gaussNorm_sum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:46:17.867799+00:00
-- url     : https://prove2.me/theorems/610ab686-158c-5035-9523-82bc170dbc24
-- title:
--   Robba: gauss Norm sum le
-- statement:
--   The Robba construction uses the gauss Norm sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L208-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L208-L221

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.gaussNorm_sum_le {ι : Type*} (s : Finset ι) (y : ι → Robba K) {ρ C : ℝ} (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hc : ∀ i ∈ s, ConvergesAt (y i).coeff ρ)
    (h : ∀ i ∈ s, gaussNorm (y i).coeff ρ ≤ C) :
    ConvergesAt (∑ i ∈ s, y i).coeff ρ ∧ gaussNorm (∑ i ∈ s, y i).coeff ρ ≤ C := by sorry
