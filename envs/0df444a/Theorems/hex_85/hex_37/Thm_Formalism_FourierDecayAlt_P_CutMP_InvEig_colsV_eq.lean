-- Prove2me | Theorems.hex_85.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_colsV_eq
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.colsV_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:00:16.464626+00:00
-- url     : https://prove2.me/theorems/85373eea-e7ca-5c5d-ab0d-6d987037539c
-- title:
--   Inv Eig: cols V eq
-- statement:
--   The Inv Eig construction uses the cols V eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L60-L65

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

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.colsV_eq (t : Fin (k + 1)) :
    colsV k r t = eV k r ∘ (⟨t.val, by have := t.isLt; omega⟩ : Fin (r + k + 1)).succAbove := by sorry
