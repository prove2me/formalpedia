-- Prove2me | Theorems.hex_86.hex_9f.Thm_GroundTheory_PAdicHodge_EigenWitt_wittToAInf_injective
-- name    : GroundTheory.PAdicHodge.EigenWitt.wittToAInf_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:46.110349+00:00
-- url     : https://prove2.me/theorems/869fa750-d687-5c7d-93e3-bafb41c257fa
-- title:
--   Eigen Witt: witt To AInf injective
-- statement:
--   The Eigen Witt construction uses the witt To AInf injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L133-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L133-L134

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

theorem GroundTheory.PAdicHodge.EigenWitt.wittToAInf_injective : Function.Injective (wittToAInf (p := p)) := by sorry
