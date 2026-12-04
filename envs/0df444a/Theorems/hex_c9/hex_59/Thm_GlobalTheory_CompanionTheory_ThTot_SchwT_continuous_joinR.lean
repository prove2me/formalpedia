-- Prove2me | Theorems.hex_c9.hex_59.Thm_GlobalTheory_CompanionTheory_ThTot_SchwT_continuous_joinR
-- name    : GlobalTheory.CompanionTheory.ThTot.SchwT.continuous_joinR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:19:39.394355+00:00
-- url     : https://prove2.me/theorems/c959bc05-6f1f-5a0b-9a5d-344458b5f9c3
-- title:
--   Schw T: continuous join R
-- statement:
--   The Schw T construction uses the continuous join R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L138-L143

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzTensorDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.ThTot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.SchwT
variable {R : Type} {tR : TopologicalSpace R} {r s p : ℕ}

theorem GlobalTheory.CompanionTheory.ThTot.SchwT.continuous_joinR :
    Continuous fun q : (Fin r → Fin p → R) × (Fin s → Fin p → R) => joinR q.1 q.2 := by sorry
