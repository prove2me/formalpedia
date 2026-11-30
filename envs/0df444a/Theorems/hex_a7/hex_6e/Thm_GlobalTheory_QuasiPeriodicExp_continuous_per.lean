-- Prove2me | Theorems.hex_a7.hex_6e.Thm_GlobalTheory_QuasiPeriodicExp_continuous_per
-- name    : GlobalTheory.QuasiPeriodicExp.continuous_per
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:41.967834+00:00
-- url     : https://prove2.me/theorems/a76e801a-2530-433c-9428-f4f90419205b
-- title:
--   Quasi Periodic Exp: continuous per
-- statement:
--   The Quasi Periodic Exp construction uses the continuous per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaQuasiPeriodicNormalForm.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaQuasiPeriodicNormalForm.lean#L12-L14

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_80.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaQuasiPeriodicNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.QuasiPeriodicExp

theorem GlobalTheory.QuasiPeriodicExp.continuous_per {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) : Continuous (per A) := by sorry
