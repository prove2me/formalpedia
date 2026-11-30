-- Prove2me | Theorems.hex_50.hex_c3.Thm_GlobalTheory_PerVol_volume_per_image_Icc
-- name    : GlobalTheory.PerVol.volume_per_image_Icc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:50.135868+00:00
-- url     : https://prove2.me/theorems/50c31943-bff1-5367-80e2-1cf0bdfde88c
-- title:
--   Per Vol: volume per image Icc
-- statement:
--   The Per Vol construction uses the volume per image Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L52-L68

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.PerVol

theorem GlobalTheory.PerVol.volume_per_image_Icc {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) :
    volume (per τ0 '' Set.Icc (0 : Fl g) 1) = ENNReal.ofReal |(τ0.map Complex.im).det| := by sorry
