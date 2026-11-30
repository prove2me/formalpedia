-- Prove2me | Theorems.hex_c3.hex_38.Thm_GroundTheory_PAdicHodge_EigenWitt_gal_smul_twist_of_degree_one
-- name    : GroundTheory.PAdicHodge.EigenWitt.gal_smul_twist_of_degree_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:50:06.515459+00:00
-- url     : https://prove2.me/theorems/c3382465-d121-53cb-9b5d-d69c74b9e633
-- title:
--   Eigen Witt: gal smul twist of degree one
-- statement:
--   The Eigen Witt construction uses the gal smul twist of degree one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L166-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFrob.lean#L166-L175

import Mathlib
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
import Definitions.hex_28.hex_50.Def_GroundTheory_PAdicHodge_UnramifiedACris
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_b9.hex_42.Def_GroundTheory_LocalFields_WeilGroupDefs
import Definitions.hex_5e.hex_9b.Def_GroundTheory_PAdicHodge_BCrisEigenFrob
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
open Polynomial GroundTheory.LocalField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
open ValuativeRel
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] L]

theorem GroundTheory.PAdicHodge.EigenWitt.gal_smul_twist_of_degree_one {w : ℤ_[p]ˣ} {b : WittVector p (Fpbar p)}
    (hb : WittVector.frobenius b = b * padicIntToWittFpbar (w : ℤ_[p])) {f : ℕ}
    (hq : Nat.card 𝓀[L] = p ^ f) {σ : Gal(PadicAlgCl p/L)}
    (hσ : unramifiedDegree L (PadicAlgCl p) σ = Multiplicative.ofAdd 1) :
    σ • wittToAInf b = IsPerfectoidField.padicIntToWitt p ((w : ℤ_[p]) ^ f) * wittToAInf b := by sorry
