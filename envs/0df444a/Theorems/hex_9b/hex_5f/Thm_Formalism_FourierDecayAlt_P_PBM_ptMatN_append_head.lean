-- Prove2me | Theorems.hex_9b.hex_5f.Thm_Formalism_FourierDecayAlt_P_PBM_ptMatN_append_head
-- name    : Formalism.FourierDecayAlt.P.PBM.ptMatN_append_head
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:13.955713+00:00
-- url     : https://prove2.me/theorems/9b5fdce9-db49-5bf8-bad0-4976d1c1eae7
-- title:
--   PBM: pt Mat N append head
-- statement:
--   The PBM construction uses the pt Mat N append head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VecVAppendSingletonEqVecVSliceAt.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VecVAppendSingletonEqVecVSliceAt.lean#L35-L38

import Definitions.hex_a6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterInt
import Definitions.hex_41.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactCoefficientAppend
import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Definitions.hex_bd.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VecVAppendSingletonEqVecVSliceAt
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
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBM.ptMatN_append_head (h : C.LPt) (ζ : ℂ) (R : ℕ) (hR : D.ptSize h = R) :
    D.ptMatN (h ++ [(1, ζ)]) R = D.ptMatN h R := by sorry
