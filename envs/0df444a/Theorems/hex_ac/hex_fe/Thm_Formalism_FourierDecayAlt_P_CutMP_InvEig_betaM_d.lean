-- Prove2me | Theorems.hex_ac.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_betaM_d
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.betaM_d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:02:07.612358+00:00
-- url     : https://prove2.me/theorems/acfeac0d-b037-598e-88a3-20f32aff465e
-- title:
--   Inv Eig: beta M d
-- statement:
--   The Inv Eig construction uses the beta M d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L179-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L179-L256

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.betaM_d {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r} (hz' : inWb k r z') (hw : w ∈ UWset k r z')
    (hm : m ∈ Nset k r) (d : Fin (r + k) → Fin (2 * r + k + 1)) (hd : StrictMono d) :
    ∑ t, beM k r z' t * ((m * w).submatrix (colsV k r t) d).det =
      (m * w).det * ∑ t, beM k r z' t * (if d = colsV k r t then 1 else 0) := by sorry
