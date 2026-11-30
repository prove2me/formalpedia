-- Prove2me | Theorems.hex_5c.hex_6a.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_arow_succ
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.arow_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:50:45.370512+00:00
-- url     : https://prove2.me/theorems/5c6aa52e-9dbd-51d3-bf6b-62c9787ce29d
-- title:
--   Rv B: arow succ
-- statement:
--   The Rv B construction uses the arow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L236-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L236-L256

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.arow_succ (c : Fin r → ℂ) (t : ℕ) (ht : t + 1 < k + 1) :
    Arow c (colsV k r ⟨t + 1, ht⟩) ⟨t + 1, ht⟩ =
      (Arow c (colsV k r ⟨t, by omega⟩) ⟨t, by omega⟩).submatrix
        (Equiv.swap (⟨r, by omega⟩ : Fin (2 * r + k + 1)) ⟨r + 1 + t, by omega⟩) id := by sorry
