-- Prove2me | Theorems.hex_7b.hex_4b.Thm_P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_herm_mulVec__7c042ee93ff4
-- name    : P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_herm_mulVec__7c042ee93ff4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:06:17.471902+00:00
-- url     : https://prove2.me/theorems/7b4bf920-1b53-560e-983d-eaec7de294d9
-- title:
--   P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature herm mul Vec  7c042ee93ff4: P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature herm mul Vec  7c042ee93ff4
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature herm mul Vec  7c042ee93ff4 construction uses the P2 M Formalism Fourier Decay Alt P Haar Mass Hermitian Curvature herm mul Vec  7c042ee93ff4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsPlaceWithVectors.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsPlaceWithVectors.lean#L79-L82

import Definitions.hex_57.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevTransportHer
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_d9.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLFinal
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_30.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsPlaceWithVectors
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HaarMassHermitianCurvature
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_herm_mulVec__7c042ee93ff4 {n : ℕ} {H g : Matrix (Fin n) (Fin n) ℂ} (hg : gᴴ * H * g = H) (v w : Fin n → ℂ) :
    herm H (g *ᵥ v) (g *ᵥ w) = herm H v w := by sorry

alias «Formalism».«FourierDecayAlt».«P».«HaarMassHermitianCurvature».«herm_mulVec'» := P2M_Formalism_FourierDecayAlt_P_HaarMassHermitianCurvature_herm_mulVec__7c042ee93ff4
