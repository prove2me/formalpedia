-- Prove2me | Theorems.hex_b0.hex_65.Thm_GlobalTheory_GoodMetric_PolyRep_ev_detModel
-- name    : GlobalTheory.GoodMetric.PolyRep.ev_detModel
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:55:13.118489+00:00
-- url     : https://prove2.me/theorems/b065a687-e710-53ba-9866-99261e6843f1
-- title:
--   Poly Rep: ev det Model
-- statement:
--   The Poly Rep construction uses the ev det Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L106-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AevalDualModel.lean#L106-L111

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_b3.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalDualModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagBundle
open scoped Matrix
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.PolyRep
variable {ι : Type} {m : ι → ℕ}

theorem GlobalTheory.GoodMetric.PolyRep.ev_detModel (τ : ι) {R : Type} [CommRing R] (A : Mat m R) (i j : Fin 1) :
    (detModel m τ).ev A i j = (A τ).det := by sorry
