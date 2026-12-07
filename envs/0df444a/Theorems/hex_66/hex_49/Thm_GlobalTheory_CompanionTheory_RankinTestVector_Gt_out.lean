-- Prove2me | Theorems.hex_66.hex_49.Thm_GlobalTheory_CompanionTheory_RankinTestVector_Gt_out
-- name    : GlobalTheory.CompanionTheory.RankinTestVector.Gt_out
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:01.670763+00:00
-- url     : https://prove2.me/theorems/66499667-265e-5ea3-a426-e29df2acb6b9
-- title:
--   Rankin Test Vector: Gt out
-- statement:
--   The Rankin Test Vector construction uses the Gt out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L495-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean#L495-L501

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
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinTestVector.Gt_out {ψ : AddChar F Circle} (hψ : IsStd ψ) {μ : Fˣ →* ℂˣ} {n : ℕ} (hn : 1 ≤ n)
    (hk : unitFiltrationUnits F n ≤ μ.ker) {y : F} (hy : y ∉ valBall F (-(n : ℤ))) :
    Gt ψ μ y = 0 := by sorry
