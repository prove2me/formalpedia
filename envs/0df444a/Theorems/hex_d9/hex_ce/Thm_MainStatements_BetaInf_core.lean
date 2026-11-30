-- Prove2me | Theorems.hex_d9.hex_ce.Thm_MainStatements_BetaInf_core
-- name    : MainStatements.BetaInf.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:52:10.947147+00:00
-- url     : https://prove2.me/theorems/d9ce35a2-b5ae-5ead-a0db-990d3a9d63d8
-- title:
--   Beta Inf: core
-- statement:
--   The Beta Inf construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BetaInfinityCoefficients/MatrixCoefficientRankOneSchur.lean#L182-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BetaInfinityCoefficients/MatrixCoefficientRankOneSchur.lean#L182-L209

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem MainStatements.BetaInf.core [CompleteSpace H] [CompleteSpace Wp] [CompleteSpace Wq] (D : B.RealPlaceData k r Wp Wq)
    {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mx k r → (H →L[ℂ] H)}
    (hσ : PI.UpqRep.IsDSHpk k r ε lam σ) (w0 : H) (a : Wp) (a' : Wq) (ha : a ≠ 0) (ha' : a' ≠ 0) (c d : ℝ)
    (hS : ∀ v w v' w' : H,
      ∫ x, ⟪w, σ (Matrix.of x) v⟫_ℂ * star ⟪w', σ (Matrix.of x) v'⟫_ℂ ∂D.μG = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ))
    (hbe : be D.z cStd D.π σ D.μW D.μN w0 w0 = (innerSL ℂ a).smulRight a)
    (hbe' : be D.z' cStd D.π' σ D.μW' D.μN w0 w0 = (innerSL ℂ a').smulRight a') :
    Integrable (fun p => B.xiTau D (1, 1) p * B.Ph D (rk1 c σ w0 a a') (rk1 c σ w0 a a') p) D.μSS ∧
      ∫ p, B.xiTau D (1, 1) p * B.Ph D (rk1 c σ w0 a a') (rk1 c σ w0 a a') p ∂D.μSS =
        ((c ^ 2 / d * (‖a‖ ^ 4 * ‖a'‖ ^ 4) : ℝ) : ℂ) := by sorry
