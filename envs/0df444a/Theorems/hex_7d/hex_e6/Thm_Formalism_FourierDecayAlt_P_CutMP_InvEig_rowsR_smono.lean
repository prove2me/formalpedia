-- Prove2me | Theorems.hex_7d.hex_e6.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_rowsR_smono
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.rowsR_smono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:01:44.811129+00:00
-- url     : https://prove2.me/theorems/7de666f0-eeb8-5a31-bfc3-0d6d6a67cb49
-- title:
--   Inv Eig: rows R smono
-- statement:
--   The Inv Eig construction uses the rows R smono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L312-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L312-L317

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

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.rowsR_smono (i : Fin (k + 1)) : StrictMono (rowsR k r i) := by sorry
