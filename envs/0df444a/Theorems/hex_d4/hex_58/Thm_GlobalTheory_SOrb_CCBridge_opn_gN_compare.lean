-- Prove2me | Theorems.hex_d4.hex_58.Thm_GlobalTheory_SOrb_CCBridge_opn_gN_compare
-- name    : GlobalTheory.SOrb.CCBridge.opn_gN_compare
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:51:29.940464+00:00
-- url     : https://prove2.me/theorems/d4583278-2121-580f-adcd-59da4a1336b4
-- title:
--   CCBridge: opn g N compare
-- statement:
--   The CCBridge construction uses the opn g N compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OpnFrobCompare.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OpnFrobCompare.lean#L42-L44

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
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace

theorem GlobalTheory.SOrb.CCBridge.opn_gN_compare (k r : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ g : Mat k r, opn g ≤ K * gN g ∧ gN g ≤ K * opn g := by sorry
