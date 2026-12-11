-- Prove2me | Theorems.hex_70.hex_05.Thm_GlobalTheory_SumBound_sum_log_le
-- name    : GlobalTheory.SumBound.sum_log_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:07:25.220321+00:00
-- url     : https://prove2.me/theorems/70051c62-74cc-59cc-837f-256b7d4db7eb
-- title:
--   Sum Bound: sum log le
-- statement:
--   The Sum Bound construction uses the sum log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedPrimeLogSumOscillationBoundLe.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedPrimeLogSumOscillationBoundLe.lean#L12-L25

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPrimesInvPredLeLoglogStatement
import Definitions.hex_f8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedPrimeLogSumOscillationBoundLe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RefSum GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.SumBound
open Finset

theorem GlobalTheory.SumBound.sum_log_le (M : ℕ) :
    ∑ p ∈ (range (M + 1)).filter Nat.Prime, Real.log p ≤ M * Real.log 4 := by sorry
