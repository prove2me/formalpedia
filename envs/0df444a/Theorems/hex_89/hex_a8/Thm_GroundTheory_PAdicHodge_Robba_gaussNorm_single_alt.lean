-- Prove2me | Theorems.hex_89.hex_a8.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_single_alt
-- name    : GroundTheory.PAdicHodge.Robba.gaussNorm_single_alt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:32.288839+00:00
-- url     : https://prove2.me/theorems/89a8d310-9ab4-5732-b38a-877fb9586c65
-- title:
--   Robba: gauss Norm single alt
-- statement:
--   The Robba construction uses the gauss Norm single alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L16-L21

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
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
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]

theorem GroundTheory.PAdicHodge.Robba.gaussNorm_single_alt (k : ℤ) (c : K) : Robba.norm1 (Robba.single k c) = ‖c‖ := by sorry
