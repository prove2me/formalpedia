-- Prove2me | Theorems.hex_90.hex_0f.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_smono_succAbove
-- name    : Formalism.FourierDecayAlt.P.CutMP.InvEig.smono_succAbove
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:00:16.54868+00:00
-- url     : https://prove2.me/theorems/900f5c17-4920-5e3f-827f-c2bb8f714285
-- title:
--   Inv Eig: smono succ Above
-- statement:
--   The Inv Eig construction uses the smono succ Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDRInvEig.lean#L39-L52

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

theorem Formalism.FourierDecayAlt.P.CutMP.InvEig.smono_succAbove {N : ℕ} (f : Fin N → Fin (N + 1)) (hf : StrictMono f) :
    ∃ j : Fin (N + 1), f = j.succAbove := by sorry
