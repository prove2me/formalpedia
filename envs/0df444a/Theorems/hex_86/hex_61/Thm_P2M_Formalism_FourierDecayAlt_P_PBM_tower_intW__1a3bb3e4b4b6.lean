-- Prove2me | Theorems.hex_86.hex_61.Thm_P2M_Formalism_FourierDecayAlt_P_PBM_tower_intW__1a3bb3e4b4b6
-- name    : P2M_Formalism_FourierDecayAlt_P_PBM_tower_intW__1a3bb3e4b4b6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:49.330446+00:00
-- url     : https://prove2.me/theorems/86612334-ac40-53bc-a8bc-1b214426dacb
-- title:
--   P2 M Formalism Fourier Decay Alt P PBM tower int W  1a3bb3e4b4b6: P2 M Formalism Fourier Decay Alt P PBM tower int W  1a3bb3e4b4b6
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBM tower int W  1a3bb3e4b4b6 construction uses the P2 M Formalism Fourier Decay Alt P PBM tower int W  1a3bb3e4b4b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L252-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MulVecBvecApply.lean#L252-L256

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

theorem P2M_Formalism_FourierDecayAlt_P_PBM_tower_intW__1a3bb3e4b4b6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : D.LevTower k r Wp Wq)
    (hT : D.TowerNormalised T) (i : ℕ) (hi : i ≤ r) (h : i + (r - i) = r) (f : Mt k r → E) :
    ∫ x, f x ∂T.base.μW' = ∫ y, f (levMt i (r - i) h y) ∂(T.bs i).μW' := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBM».«tower_intW'» := P2M_Formalism_FourierDecayAlt_P_PBM_tower_intW__1a3bb3e4b4b6
