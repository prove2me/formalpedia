-- Prove2me | Theorems.hex_64.hex_95.Thm_GlobalTheory_FundDom_fund_dom
-- name    : GlobalTheory.FundDom.fund_dom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:34:13.162797+00:00
-- url     : https://prove2.me/theorems/6495470a-313b-4a44-b625-a36048a3ac98
-- title:
--   Fund Dom: fund dom
-- statement:
--   The Fund Dom construction uses the fund dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusFundamentalDomainCovers.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusFundamentalDomainCovers.lean#L41-L55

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

theorem GlobalTheory.FundDom.fund_dom : ∀ {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ), (A.map Complex.im).det ≠ 0 →
    ∀ z : Fin g → ℂ, ∃ x ∈ Set.Icc (0 : Fl g) 1, ∃ l ∈ stdLat g, z = per A x + per A l := by sorry
