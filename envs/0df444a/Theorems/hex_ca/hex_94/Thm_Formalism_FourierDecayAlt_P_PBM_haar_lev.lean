-- Prove2me | Theorems.hex_ca.hex_94.Thm_Formalism_FourierDecayAlt_P_PBM_haar_lev
-- name    : Formalism.FourierDecayAlt.P.PBM.haar_lev
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:06:03.089387+00:00
-- url     : https://prove2.me/theorems/ca94fe6b-73ac-404e-ab90-bf76189bda8e
-- title:
--   PBM: haar lev
-- statement:
--   The PBM construction uses the haar lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L190-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L190-L227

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
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.haar_lev {r : ℕ} (o ρ : ℕ) (h : o + ρ = r) (z : Fin (2 * ρ + k + 1) → ℂ) (Z : Fin (2 * r + k + 1) → ℂ)
    (hZ : D.castV h (liftVec k o ρ z) = Z) (μ : Measure (Mt k r)) (ν : Measure (Mt k ρ))
    (hμ : B.IsHaarOn (UWset k r Z) μ) (hν : B.IsHaarOn (UWset k ρ z) ν) (hμ1 : μ Set.univ = 1)
    (hν1 : ν Set.univ = 1) : μ = ν.map (levMt o ρ h) := by sorry
