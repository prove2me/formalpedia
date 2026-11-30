-- Prove2me | Theorems.hex_4a.hex_77.Thm_UpperTheory_V_UnitaryThreeInertia_algHom_weight
-- name    : UpperTheory.V.UnitaryThreeInertia.algHom_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:21:55.161027+00:00
-- url     : https://prove2.me/theorems/4a7728b8-1d85-58be-8732-4d0ea4f37844
-- title:
--   Unitary Three Inertia: alg Hom weight
-- statement:
--   The Unitary Three Inertia construction uses the alg Hom weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L350-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L350-L361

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

theorem UpperTheory.V.UnitaryThreeInertia.algHom_weight {A : Type} [CommRing A] [Algebra O A] (J : Ideal A) [IsHausdorff J A]
    (f f' : MvPowerSeries σ O →ₐ[O] A) (t : Aˣ) (hf : ∀ i, f (X i) ∈ J)
    (h : ∀ i, f' (X i) = ((t ^ w i : Aˣ) : A) * f (X i)) {j : ℤ} {G : MvPowerSeries σ O} (hG : G ∈ wtPart O w j) :
    f' G = ((t ^ j : Aˣ) : A) * f G := by sorry
