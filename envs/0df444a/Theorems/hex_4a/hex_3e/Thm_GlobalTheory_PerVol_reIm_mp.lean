-- Prove2me | Theorems.hex_4a.hex_3e.Thm_GlobalTheory_PerVol_reIm_mp
-- name    : GlobalTheory.PerVol.reIm_mp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:57.586036+00:00
-- url     : https://prove2.me/theorems/4a3e9a0e-794e-4975-b8fc-e4f1f27c0e42
-- title:
--   Per Vol: re Im mp
-- statement:
--   The Per Vol construction uses the re Im mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumePeriodTorusEqDetImaginary.lean#L10-L21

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

theorem GlobalTheory.PerVol.reIm_mp {g : ℕ} : MeasurePreserving (reIm (g := g)) volume volume := by sorry
