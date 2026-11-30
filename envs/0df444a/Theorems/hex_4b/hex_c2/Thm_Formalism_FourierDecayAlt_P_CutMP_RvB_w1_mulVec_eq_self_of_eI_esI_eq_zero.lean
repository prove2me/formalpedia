-- Prove2me | Theorems.hex_4b.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_w1_mulVec_eq_self_of_eI_esI_eq_zero
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.w1_mulVec_eq_self_of_eI_esI_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:50:38.969882+00:00
-- url     : https://prove2.me/theorems/4bc227f0-a400-5a39-a149-dd7357f0cd8c
-- title:
--   Rv B: w1 mul Vec eq self of e I es I eq zero
-- statement:
--   The Rv B construction uses the w1 mul Vec eq self of e I es I eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L34-L46

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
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

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.w1_mulVec_eq_self_of_eI_esI_eq_zero (b : Fin r) (c : ℂ) (v : Fin (2 * r + k + 1) → ℂ) (h1 : v (eI k r b) = 0)
    (h2 : v (esI k r b) = 0) : Q.w1 k r b c *ᵥ v = v := by sorry
