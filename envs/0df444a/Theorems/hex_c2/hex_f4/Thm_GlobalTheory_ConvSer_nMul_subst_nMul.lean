-- Prove2me | Theorems.hex_c2.hex_f4.Thm_GlobalTheory_ConvSer_nMul_subst_nMul
-- name    : GlobalTheory.ConvSer.nMul_subst_nMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:27:19.042643+00:00
-- url     : https://prove2.me/theorems/c2f40d3c-cbd7-4f0b-9875-a053e5e15376
-- title:
--   Conv Ser: n Mul subst n Mul
-- statement:
--   The Conv Ser construction uses the n Mul subst n Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupNatMulSeriesProperties.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormalGroupNatMulSeriesProperties.lean#L106-L119

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConvSer
open MvPowerSeries Finsupp

theorem GlobalTheory.ConvSer.nMul_subst_nMul {R : Type*} [CommRing R] (F : FormalGroup R) (i j : ℕ) :
    (nMul F i).subst (nMul F j) = nMul F (i * j) := by sorry
