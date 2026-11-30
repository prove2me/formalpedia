-- Prove2me | Theorems.hex_97.hex_73.Thm_GlobalTheory_FundDom_per_add
-- name    : GlobalTheory.FundDom.per_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:35:56.93127+00:00
-- url     : https://prove2.me/theorems/97735a37-92ea-42a6-93e6-7bbaf19b403d
-- title:
--   Fund Dom: per add
-- statement:
--   The Fund Dom construction uses the per add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusFundamentalDomainCovers.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusFundamentalDomainCovers.lean#L8-L18

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers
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
open GlobalTheory GlobalTheory.FundDom

theorem GlobalTheory.FundDom.per_add {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (x y : Fl g) :
    per A (x + y) = per A x + per A y := by sorry
