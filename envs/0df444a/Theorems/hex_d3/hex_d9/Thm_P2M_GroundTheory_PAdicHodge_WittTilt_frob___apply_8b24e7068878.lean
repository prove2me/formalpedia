-- Prove2me | Theorems.hex_d3.hex_d9.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_frob___apply_8b24e7068878
-- name    : P2M_GroundTheory_PAdicHodge_WittTilt_frob___apply_8b24e7068878
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:03:57.033484+00:00
-- url     : https://prove2.me/theorems/d3d9f010-36e4-5ab5-89d0-aa4f46e8b81c
-- title:
--   P2 M Ground Theory PAdic Hodge Witt Tilt frob   apply 8b24e7068878: P2 M Ground Theory PAdic Hodge Witt Tilt frob   apply 8b24e7068878
-- statement:
--   The P2 M Ground Theory PAdic Hodge Witt Tilt frob   apply 8b24e7068878 construction uses the P2 M Ground Theory PAdic Hodge Witt Tilt frob   apply 8b24e7068878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L63-L64

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "K♭" => Tilt K NormedField.valuation (normInteger K) normInteger_integers p

theorem P2M_GroundTheory_PAdicHodge_WittTilt_frob___apply_8b24e7068878 (x : WittVector p K♭) :
    (frob K p).φ x = WittVector.frobeniusEquiv p K♭ x := by sorry

alias «GroundTheory».«PAdicHodge».«WittTilt».«frob_φ_apply» := P2M_GroundTheory_PAdicHodge_WittTilt_frob___apply_8b24e7068878
