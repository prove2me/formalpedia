-- Prove2me | Theorems.hex_d1.hex_9e.Thm_GlobalTheory_FormalOrigin_Extend_filt_mul_filt_le
-- name    : GlobalTheory.FormalOrigin.Extend.filt_mul_filt_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:12:06.15775+00:00
-- url     : https://prove2.me/theorems/d19e0806-e557-50b0-a68c-0eef0d355748
-- title:
--   Extend: filt mul filt le
-- statement:
--   The Extend construction uses the filt mul filt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesDegreeAdicFiltrationMulLe.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesDegreeAdicFiltrationMulLe.lean#L8-L20

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallMemFilt
import Definitions.hex_e7.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesDegreeAdicFiltrationMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend
open GlobalTheory GlobalTheory.FormalOrigin GlobalTheory.FormalOrigin.Extend

theorem GlobalTheory.FormalOrigin.Extend.filt_mul_filt_le (σ R : Type) [CommRing R] (I : Ideal R) (j k : ℕ) :
    filt (σ := σ) I j * filt I k ≤ filt I (j + k) := by sorry
