-- Prove2me | Theorems.hex_ad.hex_39.Thm_GroundTheory_PAdicHodge_EigenWitt_wittToAInf_padicIntToWittFpbar
-- name    : GroundTheory.PAdicHodge.EigenWitt.wittToAInf_padicIntToWittFpbar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:41.916508+00:00
-- url     : https://prove2.me/theorems/ad39f57f-ae12-555d-9c04-87788db143ec
-- title:
--   Eigen Witt: witt To AInf padic Int To Witt Fpbar
-- statement:
--   The Eigen Witt construction uses the witt To AInf padic Int To Witt Fpbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L145-L151

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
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
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.EigenWitt.wittToAInf_padicIntToWittFpbar (z : ℤ_[p]) :
    wittToAInf (padicIntToWittFpbar z) = IsPerfectoidField.padicIntToWitt p z := by sorry
