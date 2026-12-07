-- Prove2me | Theorems.hex_66.hex_85.Thm_GlobalTheory_CompanionTheory_NormFib_continuous_nfib
-- name    : GlobalTheory.CompanionTheory.NormFib.continuous_nfib
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:08.062853+00:00
-- url     : https://prove2.me/theorems/66855045-14a4-5f3d-ad53-2f673bc553aa
-- title:
--   Norm Fib: continuous nfib
-- statement:
--   The Norm Fib construction uses the continuous nfib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHaarMeasureComapSubtype.lean#L115-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHaarMeasureComapSubtype.lean#L115-L137

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormFib
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

theorem GlobalTheory.CompanionTheory.NormFib.continuous_nfib [ValuativeExtension F E] [FiniteDimensional F E]
    (hO : IsOpen ((normUnits F E).range : Set Fˣ)) {f : E → ℂ}
    (hf : Continuous (fun x : Eˣ => f x))
    (hinv : ∀ (x : E) (u : Eˣ), Algebra.norm F (u : E) = 1 → f (x * u) = f x) :
    Continuous (nfib E f : Fˣ → ℂ) := by sorry
