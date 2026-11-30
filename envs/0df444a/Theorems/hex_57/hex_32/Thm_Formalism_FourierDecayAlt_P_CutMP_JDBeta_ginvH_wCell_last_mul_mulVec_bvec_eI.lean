-- Prove2me | Theorems.hex_57.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_ginvH_wCell_last_mul_mulVec_bvec_eI
-- name    : Formalism.FourierDecayAlt.P.CutMP.JDBeta.ginvH_wCell_last_mul_mulVec_bvec_eI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:32.458509+00:00
-- url     : https://prove2.me/theorems/57325853-da81-5e08-98d9-5f099a497b4b
-- title:
--   JDBeta: ginv H w Cell last mul mul Vec bvec e I
-- statement:
--   The JDBeta construction uses the ginv H w Cell last mul mul Vec bvec e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPBeta.lean#L329-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPBeta.lean#L329-L334

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JDBeta
open Formalism.FourierDecayAlt.P.CutMP Matrix
noncomputable section
variable {k r : ℕ}
variable {c : Fin r → ℂ} {g : Q.Mx k r}

theorem Formalism.FourierDecayAlt.P.CutMP.JDBeta.ginvH_wCell_last_mul_mulVec_bvec_eI (hc : c ∈ OmX r) (hg : g ∈ Q.Glev k r (Fin.last r)) (a : Fin r) :
    ginvH k r (Q.wCell k r (Fin.last r) c * g) *ᵥ bvec (eI k r a) = star (c a) • bvec (esI k r a) := by sorry
