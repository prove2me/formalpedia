-- Prove2me | Theorems.hex_db.hex_28.Thm_Formalism_FourierDecayAlt_P_PBM_lev_inv
-- name    : Formalism.FourierDecayAlt.P.PBM.lev_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:54:13.997234+00:00
-- url     : https://prove2.me/theorems/db28c057-eccd-5d07-9b19-fd1fb8b17313
-- title:
--   PBM: lev inv
-- statement:
--   The PBM construction uses the lev inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VecVAppendSingletonEqVecVSliceAt.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VecVAppendSingletonEqVecVSliceAt.lean#L57-L59

import Definitions.hex_a6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterInt
import Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Definitions.hex_bd.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVAppendSingletonEqVecVSliceAt
import Theorems.hex_30.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_inv
import Theorems.hex_92.hex_9b.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_inv
import Theorems.hex_d6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ThFin_lev_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PBM.lev_inv {k R : ℕ} (y : B.Mat k 0) (hy : IsUnit y.det) : ιLev k R 0 y⁻¹ = (ιLev k R 0 y)⁻¹ := by sorry
