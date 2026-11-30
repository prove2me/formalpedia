-- Prove2me | Theorems.hex_5e.hex_60.Thm_GroundTheory_PAdicHodge_EigenWitt_exists_padicInt_of_frobenius_eq
-- name    : GroundTheory.PAdicHodge.EigenWitt.exists_padicInt_of_frobenius_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:50:03.816132+00:00
-- url     : https://prove2.me/theorems/5e600f3e-f77a-5d84-8414-1e6966e89e84
-- title:
--   Eigen Witt: exists padic Int of frobenius eq
-- statement:
--   The Eigen Witt construction uses the exists padic Int of frobenius eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L198-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenWitt.lean#L198-L207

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

theorem GroundTheory.PAdicHodge.EigenWitt.exists_padicInt_of_frobenius_eq {y : WittVector p (Fpbar p)}
    (hy : WittVector.frobenius y = y) : ∃ z : ℤ_[p], padicIntToWittFpbar z = y := by sorry
