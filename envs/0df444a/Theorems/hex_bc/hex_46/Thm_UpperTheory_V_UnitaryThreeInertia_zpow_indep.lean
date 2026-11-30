-- Prove2me | Theorems.hex_bc.hex_46.Thm_UpperTheory_V_UnitaryThreeInertia_zpow_indep
-- name    : UpperTheory.V.UnitaryThreeInertia.zpow_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:52.131924+00:00
-- url     : https://prove2.me/theorems/bc469539-e82a-4f64-86a4-b6e3b44b2b9d
-- title:
--   Unitary Three Inertia: zpow indep
-- statement:
--   The Unitary Three Inertia construction uses the zpow indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L363-L414
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L363-L414

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_25.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesEvalOfPowMem
import Definitions.hex_d8.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_WPresGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {O : Type} [CommRing O] {σ : Type} [Finite σ] (w : σ → ℤ)

theorem UpperTheory.V.UnitaryThreeInertia.zpow_indep {A : Type} [CommRing A] (t : (PowerSeries A)ˣ) (ht : (t : PowerSeries A) = PowerSeries.X + 1)
    (T : Finset ℤ) (b : ℤ → A) (h : ∑ j ∈ T, ((t ^ j : (PowerSeries A)ˣ) : PowerSeries A) * PowerSeries.C (b j) = 0) :
    ∀ j ∈ T, b j = 0 := by sorry
