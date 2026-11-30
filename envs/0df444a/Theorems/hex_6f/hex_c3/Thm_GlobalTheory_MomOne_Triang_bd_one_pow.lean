-- Prove2me | Theorems.hex_6f.hex_c3.Thm_GlobalTheory_MomOne_Triang_bd_one_pow
-- name    : GlobalTheory.MomOne.Triang.bd_one_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:01:04.439646+00:00
-- url     : https://prove2.me/theorems/6fc38646-8e97-4e29-ae16-362f995f3866
-- title:
--   Triang: bd one pow
-- statement:
--   The Triang construction uses the bd one pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormLeOfDistinct.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormLeOfDistinct.lean#L19-L27

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ed.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormLeOfDistinct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Triang
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.Triang.bd_one_pow {f : ℂ_[q]⟦X⟧} (hf : Bd 1 f) (n : ℕ) : Bd 1 (f ^ n) := by sorry
