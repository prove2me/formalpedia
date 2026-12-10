-- Prove2me | Theorems.hex_6e.hex_cd.Thm_GlobalTheory_PolFan_apply_eq_zero_of_diag
-- name    : GlobalTheory.PolFan.apply_eq_zero_of_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:41:04.777679+00:00
-- url     : https://prove2.me/theorems/6ecd2812-e19d-5b21-96b1-ff1f3910b632
-- title:
--   Pol Fan: apply eq zero of diag
-- statement:
--   The Pol Fan construction uses the apply eq zero of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsConePullOfSurjective.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsConePullOfSurjective.lean#L11-L19

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPartOfBasisOfInjective
import Definitions.hex_4e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfCoeffNeZero
import Definitions.hex_06.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConePullOfSurjective
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.apply_eq_zero_of_diag {X : Type} [AddCommGroup X] {β : LinearMap.BilinForm ℤ X} (hs : ∀ y z, β y z = β z y)
    (hp : ∀ y, 0 ≤ β y y) {y : X} (hy : β y y = 0) (z : X) : β y z = 0 := by sorry
