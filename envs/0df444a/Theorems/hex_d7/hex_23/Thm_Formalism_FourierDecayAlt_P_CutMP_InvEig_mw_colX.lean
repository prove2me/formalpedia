-- Prove2me | Theorems.hex_d7.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_mw_colX
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.mw_colX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:32.771274+00:00
-- url     : https://prove2.me/theorems/d72387da-6325-5148-8c66-37e9f573921b
-- title:
--   Inv Eig: mw col X
-- statement:
--   The Inv Eig construction uses the mw col X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L126-L129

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

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.mw_colX {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r} (hw : w ∈ UWset k r z')
    (i q : Fin (2 * r + k + 1)) (hq : q.val < r) : (m * w) i q = m i q := by sorry
