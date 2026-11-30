-- Prove2me | Theorems.hex_c3.hex_11.Thm_GlobalTheory_SOrb_CCBridge_opn_eq
-- name    : GlobalTheory.SOrb.CCBridge.opn_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:44.472191+00:00
-- url     : https://prove2.me/theorems/c31132e3-b687-520f-a163-0e99dfb0b387
-- title:
--   CCBridge: opn eq
-- statement:
--   The CCBridge construction uses the opn eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OpnFrobCompare.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OpnFrobCompare.lean#L22-L22

import Mathlib
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EnvOfMat
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OpnFrobCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.SOrb GlobalTheory.SOrb.CCBridge
open Formalism.REAL Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity

theorem GlobalTheory.SOrb.CCBridge.opn_eq {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) : opn g = ‖opEquiv n g‖ := by sorry
