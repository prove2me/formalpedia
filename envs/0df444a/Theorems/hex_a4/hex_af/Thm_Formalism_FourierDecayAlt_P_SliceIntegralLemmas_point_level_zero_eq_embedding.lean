-- Prove2me | Theorems.hex_a4.hex_af.Thm_Formalism_FourierDecayAlt_P_SliceIntegralLemmas_point_level_zero_eq_embedding
-- name    : Formalism.FourierDecayAlt.P.SliceIntegralLemmas.point_level_zero_eq_embedding
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:38.497662+00:00
-- url     : https://prove2.me/theorems/a4af7338-1e50-5881-9226-e888800c250b
-- title:
--   Slice Integral Lemmas: point level zero eq embedding
-- statement:
--   The Slice Integral Lemmas construction uses the point level zero eq embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PointLevelZeroEqEmbedding.lean#L139-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PointLevelZeroEqEmbedding.lean#L139-L148

import Definitions.hex_ad.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProperLeftVariablesDomain
import Definitions.hex_94.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbSplitPt
import Definitions.hex_a3.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhsInt
import Definitions.hex_6a.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentRankOne
import Definitions.hex_05.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastVCastV
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_ba.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNormalization
import Definitions.hex_c1.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointLevelZeroEqEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceIntegralLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.SliceIntegralLemmas.point_level_zero_eq_embedding (P : M.Par) (hj : 0 + 1 ≤ P.r) (Z : Matrix (Fin 0) (Fin 0) ℂ) (τ : ℂ)
    (γ : B.Mat P.k (P.r - (0 + 1))) : LevelPointCoordinates.x0 P.k P.r 0 hj Z τ γ = LevelPointCoordinates.mLev P 0 hj τ γ := by sorry
