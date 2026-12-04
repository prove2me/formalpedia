-- Prove2me | Theorems.hex_55.hex_b0.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_galIso___c8e6dc21a650
-- name    : P2M_GroundTheory_PAdicHodge_WittTilt_galIso___c8e6dc21a650
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:03:33.426165+00:00
-- url     : https://prove2.me/theorems/55b0de77-b30c-5642-b939-f4119d254dff
-- title:
--   P2 M Ground Theory PAdic Hodge Witt Tilt gal Iso   c8e6dc21a650: P2 M Ground Theory PAdic Hodge Witt Tilt gal Iso   c8e6dc21a650
-- statement:
--   The P2 M Ground Theory PAdic Hodge Witt Tilt gal Iso   c8e6dc21a650 construction uses the P2 M Ground Theory PAdic Hodge Witt Tilt gal Iso   c8e6dc21a650 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L145-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L145-L145

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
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
open PhiGamma
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem P2M_GroundTheory_PAdicHodge_WittTilt_galIso___c8e6dc21a650 (σ : Gal(PadicAlgCl p/K)) (x : WC p) : (galIso σ).ψ x = σ • x := by sorry

alias «GroundTheory».«PAdicHodge».«WittTilt».«galIso_ψ» := P2M_GroundTheory_PAdicHodge_WittTilt_galIso___c8e6dc21a650
