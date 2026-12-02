-- Prove2me | Theorems.hex_5e.hex_c8.Thm_Formalism_FourierDecayAlt_P_PBM_psi_rnAct
-- name    : Formalism.FourierDecayAlt.P.PBM.psi_rnAct
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:02.157269+00:00
-- url     : https://prove2.me/theorems/5ec8904c-c93f-5933-b979-8e235b77d4cb
-- title:
--   PBM: psi rn Act
-- statement:
--   The PBM construction uses the psi rn Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L402-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L402-L407

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.psi_rnAct (z0 : Fin (2 * ρ + k + 1) → ℂ) (c : ℂ) (y : B.Mat k ρ) (hy : y ∈ UWset k ρ z0)
    (x : U.RC k j ρ) :
    psi k (j + ρ) (liftVec k j ρ z0) c (U.Rn k j ρ (rnAct y⁻¹ x)) = psi k (j + ρ) (liftVec k j ρ z0) c (U.Rn k j ρ x) := by sorry
