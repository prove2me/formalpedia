-- Prove2me | Theorems.hex_7a.hex_32.Thm_GlobalTheory_CompanionTheory_RankinTestVector_test_vector_congruence_equivariance_support
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.test_vector_congruence_equivariance_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:15.273932+00:00
-- url     : https://prove2.me/theorems/7a325e09-9cbf-554e-a0a7-69cd0d9f8d2d
-- title:
--   Rankin Test Vector: test vector congruence equivariance support
-- statement:
--   The Rankin Test Vector construction uses the test vector congruence equivariance support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L181-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L181-L193

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.test_vector_congruence_equivariance_support {n : ℕ} (hn : 1 ≤ n) {μ : Fˣ →* ℂˣ} (hk : unitFiltrationUnits F n ≤ μ.ker)
    {x : GL (Fin 2) F} (hx : x ∈ GLnLocal.integralGL F 2) (hc : x 1 0 ∈ valBall F (n : ℤ))
    {d : Fˣ} (hd : (d : F) = x 1 1) {r : Fin 2 → F} (hr : Sup n r) :
    phi0 n μ (r ᵥ* (x : Matrix (Fin 2) (Fin 2) F)) = ((μ d : ℂˣ) : ℂ) * phi0 n μ r := by sorry
