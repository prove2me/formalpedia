-- Prove2me | Theorems.hex_6d.hex_84.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_expand
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.det_Mr_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:53.500546+00:00
-- url     : https://prove2.me/theorems/6d84c1cc-678a-5236-aa59-3fadde5b5aa0
-- title:
--   RInv CB: det Mr expand
-- statement:
--   The RInv CB construction uses the det Mr expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L97-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L97-L164

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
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

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.det_Mr_expand (R0 : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ)
    (c : Fin (r + k) → Fin (2 * r + k + 1) → ℂ) :
    (Mr k r R0 (fun l => ∑ j, c l j • bvec j)).det =
      ∑ J : Fin (r + k) → Fin (2 * r + k + 1), (∏ l, c l (J l)) * (Mr k r R0 (fun l => bvec (J l))).det := by sorry
