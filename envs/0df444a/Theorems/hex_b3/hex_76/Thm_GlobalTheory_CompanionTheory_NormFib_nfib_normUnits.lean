-- Prove2me | Theorems.hex_b3.hex_76.Thm_GlobalTheory_CompanionTheory_NormFib_nfib_normUnits
-- name    : GlobalTheory.CompanionTheory.NormFib.nfib_normUnits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:32.390572+00:00
-- url     : https://prove2.me/theorems/b37671d9-9938-5b33-a5ed-669a1cfeb379
-- title:
--   Norm Fib: nfib norm Units
-- statement:
--   The Norm Fib construction uses the nfib norm Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHaarMeasureComapSubtype.lean#L91-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHaarMeasureComapSubtype.lean#L91-L102

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_bb.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventually
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHaarMeasureComapSubtype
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
omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

theorem GlobalTheory.CompanionTheory.NormFib.nfib_normUnits {f : E → ℂ}
    (hinv : ∀ (x : E) (u : Eˣ), Algebra.norm F (u : E) = 1 → f (x * u) = f x) (x : Eˣ) :
    nfib E f (normUnits F E x) = f x := by sorry
