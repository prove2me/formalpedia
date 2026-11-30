-- Prove2me | Theorems.hex_b7.hex_52.Thm_UpperTheory_V_UnitaryThreeInertia_isAdicComplete_of_pow_le
-- name    : UpperTheory.V.UnitaryThreeInertia.isAdicComplete_of_pow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:07.125963+00:00
-- url     : https://prove2.me/theorems/b752e507-e8a3-40f9-9ea2-709e0efa46a7
-- title:
--   Unitary Three Inertia: is Adic Complete of pow le
-- statement:
--   The Unitary Three Inertia construction uses the is Adic Complete of pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/WPresGen.lean#L10-L14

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

theorem UpperTheory.V.UnitaryThreeInertia.isAdicComplete_of_pow_le {A : Type} [CommRing A] {K J : Ideal A} {N : ℕ} (h : J ^ N ≤ K) (hKJ : K ≤ J)
    [IsAdicComplete K A] : IsAdicComplete J A := by sorry
