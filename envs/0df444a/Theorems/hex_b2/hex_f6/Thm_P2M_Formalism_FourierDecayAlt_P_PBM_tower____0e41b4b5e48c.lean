-- Prove2me | Theorems.hex_b2.hex_f6.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_tower____0e41b4b5e48c
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_tower____0e41b4b5e48c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:48.152659+00:00
-- url     : https://prove2.me/theorems/b2f6f5bf-b2da-5f1a-a2cf-74544a7caf5e
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM tower    0e41b4b5e48c: P2 M Formalism Fourier Decay Alt P PBM tower    0e41b4b5e48c
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM tower    0e41b4b5e48c construction uses the P2 M Formalism Fourier Decay Alt P PBM tower    0e41b4b5e48c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L278-L280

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
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_PBM_tower____0e41b4b5e48c (T : D.LevTower k r Wp Wq) (i : ℕ) (hi : i ≤ r) (h : i + (r - i) = r) (y : Mt k (r - i)) :
    (T.bs i).π' (Matrix.of y) = T.base.π' (Matrix.of (levMt i (r - i) h y)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«tower_π'» := P2M_Formalism_FourierDecayAlt_P_PBM_tower____0e41b4b5e48c
