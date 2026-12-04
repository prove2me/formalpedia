-- Prove2me | Theorems.hex_90.hex_8a.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_ccCoefM_mono
-- name    : Formalism.FourierDecayAlt.P.LastBlockContinuity.ccCoefM_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:55:03.90973+00:00
-- url     : https://prove2.me/theorems/908a8ce9-1017-58c4-881d-586a86055ccd
-- title:
--   Last Block Continuity: cc Coef M mono
-- statement:
--   The Last Block Continuity construction uses the cc Coef M mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CcCoefMMono.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CcCoefMMono.lean#L82-L85

import Definitions.hex_09.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousUnipotentVectorScalar
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit
import Definitions.hex_3d.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CcCoefMMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.LastBlockContinuity.ccCoefM_mono {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] {Bs : B.RealPlaceData k r Wp Wq} {A : ℝ} {mm : ℕ} {e e' : ℝ} {F : B.Mat k r → (Wq →L[ℂ] Wp)}
    (h : JC.CCCoefM Bs A mm e F) (he : e' ≤ e) : JC.CCCoefM Bs A mm e' F := by sorry
