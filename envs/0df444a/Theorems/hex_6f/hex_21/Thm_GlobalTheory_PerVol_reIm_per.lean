-- Prove2me | Theorems.hex_6f.hex_21.Thm_GlobalTheory_PerVol_reIm_per
-- name    : GlobalTheory.PerVol.reIm_per
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:37.022803+00:00
-- url     : https://prove2.me/theorems/6f21f716-d9f9-5f33-85e4-6781dd0d5b5c
-- title:
--   Per Vol: re Im per
-- statement:
--   The Per Vol construction uses the re Im per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L33-L42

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

theorem GlobalTheory.PerVol.reIm_per {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) :
    reIm (per τ0 x) = Matrix.toLin' (perMat τ0) x := by sorry
