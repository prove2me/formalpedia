-- Prove2me | Theorems.hex_83.hex_04.Thm_GlobalTheory_MultiMahler_norm_curryFirst_le
-- name    : GlobalTheory.MultiMahler.norm_curryFirst_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:38:26.855616+00:00
-- url     : https://prove2.me/theorems/83045199-d25b-4e70-9f59-0a315490b092
-- title:
--   Multi Mahler: norm curry First le
-- statement:
--   The Multi Mahler construction uses the norm curry First le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMeasureOfBoundedMoments.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMeasureOfBoundedMoments.lean#L27-L33

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter
open scoped BigOperators Topology
open GlobalTheory GlobalTheory.MultiMahler
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MultiMahler.norm_curryFirst_le {g : ℕ} (F : C(Fin (g + 1) → ℤ_[q], ℂ_[q])) :
    ‖curryFirst F‖ ≤ ‖F‖ := by sorry
