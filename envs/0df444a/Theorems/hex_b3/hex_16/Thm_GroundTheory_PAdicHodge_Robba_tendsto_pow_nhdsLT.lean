-- Prove2me | Theorems.hex_b3.hex_16.Thm_GroundTheory_PAdicHodge_Robba_tendsto_pow_nhdsLT
-- name    : GroundTheory.PAdicHodge.Robba.tendsto_pow_nhdsLT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:46:24.432747+00:00
-- url     : https://prove2.me/theorems/b316b77e-11dd-5e1f-9cef-35148c304bd1
-- title:
--   Robba: tendsto pow nhds LT
-- statement:
--   The Robba construction uses the tendsto pow nhds LT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L143-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaDegree.lean#L143-L149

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

theorem GroundTheory.PAdicHodge.Robba.tendsto_pow_nhdsLT {Q : ℕ} (hQ : 0 < Q) :
    Tendsto (fun ρ : ℝ => ρ ^ Q) (𝓝[<] 1) (𝓝[<] 1) := by sorry
