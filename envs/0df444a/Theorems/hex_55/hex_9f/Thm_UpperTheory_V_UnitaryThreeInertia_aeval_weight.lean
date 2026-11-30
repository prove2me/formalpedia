-- Prove2me | Theorems.hex_55.hex_9f.Thm_UpperTheory_V_UnitaryThreeInertia_aeval_weight
-- name    : UpperTheory.V.UnitaryThreeInertia.aeval_weight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:40:40.180998+00:00
-- url     : https://prove2.me/theorems/559f1647-50d3-49c3-8e15-f2aa6f9f28fa
-- title:
--   Unitary Three Inertia: aeval weight
-- statement:
--   The Unitary Three Inertia construction uses the aeval weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L324-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L324-L348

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

theorem UpperTheory.V.UnitaryThreeInertia.aeval_weight {A : Type} [CommRing A] [Algebra O A] (z : σ → A) (t : Aˣ) (j : ℤ) (p : MvPolynomial σ O)
    (hp : ∀ d, Finsupp.weight w d ≠ j → p.coeff d = 0) :
    MvPolynomial.aeval (fun i => ((t ^ w i : Aˣ) : A) * z i) p = ((t ^ j : Aˣ) : A) * MvPolynomial.aeval z p := by sorry
