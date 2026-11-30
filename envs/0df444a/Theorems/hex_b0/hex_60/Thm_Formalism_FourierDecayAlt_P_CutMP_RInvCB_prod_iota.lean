-- Prove2me | Theorems.hex_b0.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_prod_iota
-- name    : Formalism.FourierDecayAlt.P.CutMP.RInvCB.prod_iota
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:59.02454+00:00
-- url     : https://prove2.me/theorems/b06062dd-b13d-55c1-802e-3f7177096148
-- title:
--   RInv CB: prod iota
-- statement:
--   The RInv CB construction uses the prod iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L81-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvCB.lean#L81-L95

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

theorem Formalism.FourierDecayAlt.P.CutMP.RInvCB.prod_iota (f : Fin (2 * r + k + 1) → ℂ) (hf : ∀ q : Fin (2 * r + k + 1), q.val ≤ r → f q = 1) :
    ∏ q, f q = ∏ l : Fin (r + k), f (iota k r l) := by sorry
