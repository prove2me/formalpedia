-- Prove2me | Theorems.hex_d2.hex_ec.Thm_GlobalTheory_LKTrip_HTGroup_sim_pos_of_isEllR
-- name    : GlobalTheory.LKTrip.HTGroup.sim_pos_of_isEllR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:06:10.805833+00:00
-- url     : https://prove2.me/theorems/d2ec22ea-dcab-5143-bf71-0bbaf15a407d
-- title:
--   HTGroup: sim pos of is Ell R
-- statement:
--   The HTGroup construction uses the sim pos of is Ell R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L624-L640
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L624-L640

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
open GlobalTheory.LKTrip.HTGroup
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)

theorem GlobalTheory.LKTrip.HTGroup.sim_pos_of_isEllR {γ : G.GR} (h : G.IsEllR γ) : 0 < (((γ : (ℝ ⊗[ℚ] G.C)ˣ × ℝˣ).2 : ℝˣ) : ℝ) := by sorry
