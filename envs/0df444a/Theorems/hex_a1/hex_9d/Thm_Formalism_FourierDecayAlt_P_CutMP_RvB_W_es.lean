-- Prove2me | Theorems.hex_a1.hex_9d.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_W_es
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.W_es
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:50:44.130587+00:00
-- url     : https://prove2.me/theorems/a19d3470-aea1-563a-b9f7-9ef139cee79e
-- title:
--   Rv B: W es
-- statement:
--   The Rv B construction uses the W es property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L104-L106

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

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

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.W_es (c : Fin r → ℂ) (a : Fin r) :
    Q.wCell k r (Fin.last r) c *ᵥ bvec (esI k r a) = (star (c a))⁻¹ • bvec (eI k r a) := by sorry
