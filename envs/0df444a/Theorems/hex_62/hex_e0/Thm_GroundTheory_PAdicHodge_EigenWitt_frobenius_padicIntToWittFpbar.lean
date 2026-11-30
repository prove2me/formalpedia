-- Prove2me | Theorems.hex_62.hex_e0.Thm_GroundTheory_PAdicHodge_EigenWitt_frobenius_padicIntToWittFpbar
-- name    : GroundTheory.PAdicHodge.EigenWitt.frobenius_padicIntToWittFpbar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:50:04.914937+00:00
-- url     : https://prove2.me/theorems/62e07144-00e3-5c89-9688-67e5e76e5662
-- title:
--   Eigen Witt: frobenius padic Int To Witt Fpbar
-- statement:
--   The Eigen Witt construction uses the frobenius padic Int To Witt Fpbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L167-L170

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

theorem GroundTheory.PAdicHodge.EigenWitt.frobenius_padicIntToWittFpbar (z : ℤ_[p]) :
    WittVector.frobenius (padicIntToWittFpbar z) = padicIntToWittFpbar z := by sorry
