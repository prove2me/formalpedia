-- Prove2me | Theorems.hex_66.hex_21.Thm_GlobalTheory_CtAbs_countable_subgroupOf
-- name    : GlobalTheory.CtAbs.countable_subgroupOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:35.565274+00:00
-- url     : https://prove2.me/theorems/6621c51b-09bf-4e6e-be18-8a196b2c1bec
-- title:
--   Ct Abs: countable subgroup Of
-- statement:
--   The Ct Abs construction uses the countable subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalDomainEqConstantTerm.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalDomainEqConstantTerm.lean#L35-L41

import Mathlib
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOne
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.CtAbs

theorem GlobalTheory.CtAbs.countable_subgroupOf {G : Type} [Group G] (N Γ : Subgroup G) [Countable Γ] :
    Countable (Γ.subgroupOf N) := by sorry
