-- Prove2me | Theorems.hex_48.hex_ff.Thm_GlobalTheory_Published_formalDegreeCompactDual_iff
-- name    : GlobalTheory.Published.formalDegreeCompactDual_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:34:42.923282+00:00
-- url     : https://prove2.me/theorems/48ff20ef-ef36-4490-93cd-5353c8729ed9
-- title:
--   Published: formal Degree Compact Dual iff
-- statement:
--   The Published construction uses the formal Degree Compact Dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FormalDegreeCompactDualIff.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/FormalDegreeCompactDualIff.lean#L24-L24

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S MeasureTheory
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.formalDegreeCompactDual_iff : FormalDegreeCompactDual ↔ GlobalTheory.Mem.Vol.FormalDegreeFormula₂ := by sorry
