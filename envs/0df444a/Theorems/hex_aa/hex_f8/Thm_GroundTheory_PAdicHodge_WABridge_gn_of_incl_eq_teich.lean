-- Prove2me | Theorems.hex_aa.hex_f8.Thm_GroundTheory_PAdicHodge_WABridge_gn_of_incl_eq_teich
-- name    : GroundTheory.PAdicHodge.WABridge.gn_of_incl_eq_teich
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:55:32.364479+00:00
-- url     : https://prove2.me/theorems/aaf84319-70a6-5d29-bb3f-466485893d8a
-- title:
--   WABridge: gn of incl eq teich
-- statement:
--   The WABridge construction uses the gn of incl eq teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WABridgeCris.lean#L68-L71

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.WABridge.gn_of_incl_eq_teich {x : AInf ℂ_[p] p} {a : Cb p} (h : incl ℂ_[p] p x = (𝓣).teich a)
    {ρ : ℝ} (hρ0 : 0 < ρ) : gn ℂ_[p] p ρ (algebraMap _ 𝔸 x) = ‖a‖ := by sorry
