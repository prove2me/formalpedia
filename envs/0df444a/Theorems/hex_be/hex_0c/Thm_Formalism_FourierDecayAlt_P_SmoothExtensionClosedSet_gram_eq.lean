-- Prove2me | Theorems.hex_be.hex_0c.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_gram_eq
-- name    : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.gram_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:42:49.689456+00:00
-- url     : https://prove2.me/theorems/be0cdce0-b4ab-5a6a-bbd5-1de11ba1124b
-- title:
--   Smooth Extension Closed Set: gram eq
-- statement:
--   The Smooth Extension Closed Set construction uses the gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L197-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FlagStabilizerFixesFrame.lean#L197-L200

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Theorems.hex_ca.hex_50.Thm_PI_FrameInd_UPosW_gram_eq
import Theorems.hex_cc.hex_c9.Thm_PI_StabSplit_gram_eq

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

theorem Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.gram_eq (z z' : Fin (2 * r + k + 1) → ℂ) (g : B.Mat k r) :
    gramOf (Hpk k r) (gramVec k r z z' g) = gramM k r z z' g := by sorry
