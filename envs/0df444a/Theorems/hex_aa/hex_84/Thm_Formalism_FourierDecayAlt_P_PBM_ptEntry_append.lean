-- Prove2me | Theorems.hex_aa.hex_84.Thm_Formalism_FourierDecayAlt_P_PBM_ptEntry_append
-- name    : Formalism.FourierDecayAlt.P.PBM.ptEntry_append
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:50:03.972068+00:00
-- url     : https://prove2.me/theorems/aa84fac1-5a45-540e-95b4-5991dc1cf754
-- title:
--   PBM: pt Entry append
-- statement:
--   The PBM construction uses the pt Entry append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjugateBlockSingleLastColumn.lean#L13-L24

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_48.hex_06.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptEntry_append

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM

theorem Formalism.FourierDecayAlt.P.PBM.ptEntry_append (h l : C.LPt) (a b : ℕ) :
    D.ptEntry (h ++ l) a b =
      if a < D.ptSize h ∧ b < D.ptSize h then D.ptEntry h a b
      else if D.ptSize h ≤ a ∧ D.ptSize h ≤ b then D.ptEntry l (a - D.ptSize h) (b - D.ptSize h) else 0 := by sorry
