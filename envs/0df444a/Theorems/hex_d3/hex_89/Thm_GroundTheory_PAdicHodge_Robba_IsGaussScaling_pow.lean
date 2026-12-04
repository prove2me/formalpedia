-- Prove2me | Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow
-- name    : GroundTheory.PAdicHodge.Robba.IsGaussScaling.pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:46:16.537187+00:00
-- url     : https://prove2.me/theorems/d38945ae-1737-5671-9c9b-d8d1213c40ef
-- title:
--   Is Gauss Scaling: pow
-- statement:
--   The Is Gauss Scaling construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L151-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L151-L157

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

theorem GroundTheory.PAdicHodge.Robba.IsGaussScaling.pow {ψ : Robba K →+* Robba K} {Q : ℕ} (h : IsGaussScaling ψ Q)
    (hQ : 0 < Q) : ∀ d : ℕ, IsGaussScaling (ψ ^ d) (Q ^ d)
  := by sorry
