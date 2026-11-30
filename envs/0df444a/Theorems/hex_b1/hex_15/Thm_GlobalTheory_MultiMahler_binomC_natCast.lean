-- Prove2me | Theorems.hex_b1.hex_15.Thm_GlobalTheory_MultiMahler_binomC_natCast
-- name    : GlobalTheory.MultiMahler.binomC_natCast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:37:50.730025+00:00
-- url     : https://prove2.me/theorems/b115df41-0209-5993-9f6c-bfb8014a879f
-- title:
--   Multi Mahler: binom C nat Cast
-- statement:
--   The Multi Mahler construction uses the binom C nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMeasureOfBoundedMoments.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsMeasureOfBoundedMoments.lean#L101-L103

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

theorem GlobalTheory.MultiMahler.binomC_natCast (k n : ℕ) : binomC k (n : ℤ_[q]) = (n.choose k : ℂ_[q]) := by sorry
