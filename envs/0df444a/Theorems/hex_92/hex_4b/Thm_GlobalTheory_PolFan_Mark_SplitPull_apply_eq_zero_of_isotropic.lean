-- Prove2me | Theorems.hex_92.hex_4b.Thm_GlobalTheory_PolFan_Mark_SplitPull_apply_eq_zero_of_isotropic
-- name    : GlobalTheory.PolFan.Mark.SplitPull.apply_eq_zero_of_isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:09:11.137604+00:00
-- url     : https://prove2.me/theorems/924bd75f-8ba4-5b5b-bb54-194034b5ba29
-- title:
--   Split Pull: apply eq zero of isotropic
-- statement:
--   The Split Pull construction uses the apply eq zero of isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsMarkedBalancedIntFormPullbackIffSplitSurjectio.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsMarkedBalancedIntFormPullbackIffSplitSurjectio.lean#L10-L17

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMarkedBalancedIntFormPullbackIffSplitSurjectio
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.PolFan.Mark.SplitPull

theorem GlobalTheory.PolFan.Mark.SplitPull.apply_eq_zero_of_isotropic {X : Type} [AddCommGroup X] {x : LinearMap.BilinForm ℤ X}
    (hs : ∀ y z, x y z = x z y) (hp : ∀ y, 0 ≤ x y y) {d : X} (hd : x d d = 0) (z : X) : x d z = 0 := by sorry
