-- Prove2me | Theorems.hex_d2.hex_99.Thm_GlobalTheory_WhitBump_continuous_sdM_of
-- name    : GlobalTheory.WhitBump.continuous_sdM_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:18.403088+00:00
-- url     : https://prove2.me/theorems/d29999a2-d48c-5e32-9073-0a4d34e6501e
-- title:
--   Whit Bump: continuous sd M of
-- statement:
--   The Whit Bump construction uses the continuous sd M of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerBumpArchimedeanFactorOneNeZero.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWhittakerBumpArchimedeanFactorOneNeZero.lean#L22-L25

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerBumpArchimedeanFactorOneNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump
variable (E : Type) [Field E] [NumberField E] [IsTotallyComplex E]
variable {E} {n : ℕ}

theorem GlobalTheory.WhitBump.continuous_sdM_of : Continuous fun x : Lie E n => sdM (Matrix.of x) := by sorry
