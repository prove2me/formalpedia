-- Prove2me | Theorems.hex_84.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_A0_eq_herm_mulVec_bvec_wv
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.A0_eq_herm_mulVec_bvec_wv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:41.441577+00:00
-- url     : https://prove2.me/theorems/84d202d8-4358-51b8-b251-f53bfed269a2
-- title:
--   RInv CB: A0 eq herm mul Vec bvec wv
-- statement:
--   The RInv CB construction uses the A0 eq herm mul Vec bvec wv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L490-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L490-L492

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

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

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.A0_eq_herm_mulVec_bvec_wv (z : Fin (2 * r + k + 1) → ℂ) (g : Q.Mx k r) (p : Fin (2 * r + k + 1)) :
    A0 k r z g p = fun q => herm (Hpk k r) (g *ᵥ bvec q) (wv k r z p) := by sorry
