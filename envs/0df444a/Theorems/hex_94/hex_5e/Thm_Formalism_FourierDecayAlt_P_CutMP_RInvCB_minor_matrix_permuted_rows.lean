-- Prove2me | Theorems.hex_94.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_minor_matrix_permuted_rows
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.minor_matrix_permuted_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:02:02.353681+00:00
-- url     : https://prove2.me/theorems/945eb748-cfad-5592-aecf-0cfb181026c0
-- title:
--   RInv CB: minor matrix permuted rows
-- statement:
--   The RInv CB construction uses the minor matrix permuted rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L540-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L540-L556

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.minor_matrix_permuted_rows (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (v : Fin (r + k) → Fin (2 * r + k + 1) → ℂ) :
    Mr k r (C0 k r z g) v = (Mr k r (C0' k r z g) v).submatrix (sigF_inv k r).toPerm id := by sorry
