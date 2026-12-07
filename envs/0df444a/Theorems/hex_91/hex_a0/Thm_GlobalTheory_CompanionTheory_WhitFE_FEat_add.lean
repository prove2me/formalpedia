-- Prove2me | Theorems.hex_91.hex_a0.Thm_GlobalTheory_CompanionTheory_WhitFE_FEat_add
-- name    : GlobalTheory.CompanionTheory.WhitFE.FEat.add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:03.43249+00:00
-- url     : https://prove2.me/theorems/91a0eff7-2244-5df4-9ba5-83299d9f7b43
-- title:
--   FEat: add
-- statement:
--   The FEat construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalEquationGeneric.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctionalEquationGeneric.lean#L35-L56

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Definitions.hex_3c.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVanishingAtZero
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_d1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationGeneric
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhitFE.FEat.add {ψ : AddChar F Circle} {μ₁ μ₂ c : Fˣ →* ℂˣ} {s : ℂ} {W W' : GL (Fin 2) F → ℂ}
    (h : FEat ψ μ₁ μ₂ c s W) (h' : FEat ψ μ₁ μ₂ c s W') : FEat ψ μ₁ μ₂ c s (W + W') := by sorry
