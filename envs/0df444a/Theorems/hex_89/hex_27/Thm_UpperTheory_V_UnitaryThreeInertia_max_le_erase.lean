-- Prove2me | Theorems.hex_89.hex_27.Thm_UpperTheory_V_UnitaryThreeInertia_max_le_erase
-- name    : UpperTheory.V.UnitaryThreeInertia.max_le_erase
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:25.756466+00:00
-- url     : https://prove2.me/theorems/892701c2-35cc-4e6f-bb53-e09ad67fc3c3
-- title:
--   Unitary Three Inertia: max le erase
-- statement:
--   The Unitary Three Inertia construction uses the max le erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L263-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L263-L316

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
variable {O R : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R] [IsCO O R]

theorem UpperTheory.V.UnitaryThreeInertia.max_le_erase {σ : Type} [Fintype σ] (π : MvPowerSeries σ O →ₐ[O] R) (hz : ∀ i, π (X i) ∈ maximalIdeal R)
    {f : MvPowerSeries σ O} (hf : π f = 0) {i : σ} (hi : IsUnit (coeff (Finsupp.single i 1) f)) :
    π (X i) ∈ Ideal.span ((fun k => π (X k)) '' {k | k ≠ i}) ⊔ (maximalIdeal O).map (algebraMap O R) ⊔
      maximalIdeal R ^ 2 := by sorry
