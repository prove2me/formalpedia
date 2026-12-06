-- Prove2me | Theorems.hex_63.hex_55.Thm_GlobalTheory_CompanionTheory_RmModel_skew_frame
-- name    : GlobalTheory.CompanionTheory.RmModel.skew_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:10:10.16138+00:00
-- url     : https://prove2.me/theorems/63558c65-9f4e-5385-8e34-4e93162648d5
-- title:
--   Rm Model: skew frame
-- statement:
--   The Rm Model construction uses the skew frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHighestWeightHermitianDerivation.lean#L216-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsHighestWeightHermitianDerivation.lean#L216-L228

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_e8.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableCoeffRowAct
import Definitions.hex_59.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtMulVec
import Definitions.hex_c7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineInverse
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Definitions.hex_c1.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandInfinitesimalCharacter
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationRepUnitaryModel
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_21.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightHermitianDerivation
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RmHol
open PositivityTheory.RgTw (Mat)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmModel
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ν : Fin n → ℤ} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [FiniteDimensional ℂ L]
  (e : (Jd n ν → ℂ) ≃ₗ[ℂ] L)
variable (he : ∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (x y : Jd n ν → ℂ),
  ⟪e (Rm ν k.1 *ᵥ x), e (Rm ν k.1 *ᵥ y)⟫_ℂ = ⟪e x, e y⟫_ℂ)
include he

theorem GlobalTheory.CompanionTheory.RmModel.skew_frame (X : Mat n) (hX : Xᴴ = -X) (x y : Jd n ν → ℂ) :
    ⟪e (XA ν X *ᵥ x), e y⟫_ℂ + ⟪e x, e (XA ν X *ᵥ y)⟫_ℂ = 0 := by sorry
