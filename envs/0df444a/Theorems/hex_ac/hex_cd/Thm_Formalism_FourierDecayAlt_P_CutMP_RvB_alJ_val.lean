-- Prove2me | Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_alJ_val
-- name    : Formalism.FourierDecayAlt.P.CutMP.RvB.alJ_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:50:44.987732+00:00
-- url     : https://prove2.me/theorems/accd4034-27a3-53c8-929a-9c25a6dfe856
-- title:
--   Rv B: al J val
-- statement:
--   The Rv B construction uses the al J val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L383-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMBeta.lean#L383-L394

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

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
variable {c : Fin r → ℂ} {g : Q.Mx k r}

theorem Formalism.FourierDecayAlt.P.CutMP.RvB.alJ_val (hc : c ∈ OmX r) (hg : g ∈ Q.Glev k r (Fin.last r)) {z : Fin (2 * r + k + 1) → ℂ}
    (hz : inWb k r z) (J : Fin (r + k) → Fin (2 * r + k + 1)) (hJ : StrictMono J) :
    alJ k r z (Q.wCell k r (Fin.last r) c * g) J =
      ∑ s : Fin (k + 1), (herm (Hpk k r) (g *ᵥ bvec (wI k r s)) z * ((-1) ^ (s : ℕ) * ∏ a, c a)) *
        (if J = colsV k r s then 1 else 0) := by sorry
