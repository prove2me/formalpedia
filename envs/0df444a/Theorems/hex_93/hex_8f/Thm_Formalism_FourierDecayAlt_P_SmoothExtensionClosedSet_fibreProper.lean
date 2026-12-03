-- Prove2me | Theorems.hex_93.hex_8f.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_fibreProper
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.fibreProper
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:59:59.366267+00:00
-- url     : https://prove2.me/theorems/938fee04-163d-58f0-9706-5e586faeb512
-- title:
--   Smooth Extension Closed Set: fibre Proper
-- statement:
--   The Smooth Extension Closed Set construction uses the fibre Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L226-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L226-L365

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.fibreProper (z z' : Fin (2 * r + k + 1) → ℂ) (hstd : C2.Std k r z z') (Kg : Set (B.Mat k r))
    (hK : IsCompact Kg) (hKpos : ∀ g ∈ Kg, C2.PosPt k r z z' g) (R : ℝ) :
    ∃ Rp : ℝ, ∀ g ∈ Kg, ∀ h ∈ UWset k r z, ∀ n ∈ C2.N0set k r z, ∀ h' ∈ UWset k r z',
      ∀ n' ∈ C2.N0set k r z', B.gN (h⁻¹ * n⁻¹ * g * n' * h') ≤ R →
        B.gN h ≤ Rp ∧ B.gN n ≤ Rp ∧ B.gN h' ≤ Rp ∧ B.gN n' ≤ Rp := by sorry
