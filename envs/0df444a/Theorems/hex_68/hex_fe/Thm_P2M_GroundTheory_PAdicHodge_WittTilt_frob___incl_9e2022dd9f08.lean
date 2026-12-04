-- Prove2me | Theorems.hex_68.hex_fe.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_frob___incl_9e2022dd9f08
-- name    : P2M_GroundTheory_PAdicHodge_WittTilt_frob___incl_9e2022dd9f08
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:03:59.142497+00:00
-- url     : https://prove2.me/theorems/68fe1a84-cffe-5ed4-b34a-166ae42df51c
-- title:
--   P2 M Ground Theory PAdic Hodge Witt Tilt frob   incl 9e2022dd9f08: P2 M Ground Theory PAdic Hodge Witt Tilt frob   incl 9e2022dd9f08
-- statement:
--   The P2 M Ground Theory PAdic Hodge Witt Tilt frob   incl 9e2022dd9f08 construction uses the P2 M Ground Theory PAdic Hodge Witt Tilt frob   incl 9e2022dd9f08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L70-L72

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

theorem P2M_GroundTheory_PAdicHodge_WittTilt_frob___incl_9e2022dd9f08 (x : AInf K p) :
    (frob K p).φ (incl K p x) = incl K p (WittVector.frobeniusEquiv p 𝒪♭ x) := by sorry

alias «GroundTheory».«PAdicHodge».«WittTilt».«frob_φ_incl» := P2M_GroundTheory_PAdicHodge_WittTilt_frob___incl_9e2022dd9f08
