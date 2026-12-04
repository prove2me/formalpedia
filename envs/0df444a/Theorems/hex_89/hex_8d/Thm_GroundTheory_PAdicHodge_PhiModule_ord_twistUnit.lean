-- Prove2me | Theorems.hex_89.hex_8d.Thm_GroundTheory_PAdicHodge_PhiModule_ord_twistUnit
-- name    : GroundTheory.PAdicHodge.PhiModule.ord_twistUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:31.586913+00:00
-- url     : https://prove2.me/theorems/898d9425-997d-5c45-8f9b-45e9b9aee30d
-- title:
--   Phi Module: ord twist Unit
-- statement:
--   The Phi Module construction uses the ord twist Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L109-L111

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
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)

theorem GroundTheory.PAdicHodge.PhiModule.ord_twistUnit (c : ℤ) : Robba.ord (twistUnit (K := K) c) = -c := by sorry
