-- Prove2me | Theorems.hex_c0.hex_31.Thm_GlobalTheory_bddSec_pow_succ_and_constTerm_pow_succ
-- name    : GlobalTheory.bddSec_pow_succ_and_constTerm_pow_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:08:19.47215+00:00
-- url     : https://prove2.me/theorems/c031baa2-634e-5497-8fe5-6adeb93a98bf
-- title:
--   Global Theory: bdd Sec pow succ and const Term pow succ
-- statement:
--   The Global Theory construction uses the bdd Sec pow succ and const Term pow succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/BddSecPowSuccAndConstTermPowSucc.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/BddSecPowSuccAndConstTermPowSucc.lean#L12-L25

import Mathlib
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_47.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivityHolds
import Definitions.hex_52.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionHolds
import Definitions.hex_fa.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecMulAndConstTermMul
import Definitions.hex_be.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecPowSuccAndConstTermPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory

theorem GlobalTheory.bddSec_pow_succ_and_constTerm_pow_succ
    (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r)
    (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ) (hP : X.IsBddSec la P) (m : ℕ) :
    X.IsBddSec ((m + 1) • la) (P ^ (m + 1)) ∧ ∀ ξ, X.IsIso ξ → ∀ x ∈ X.dom,
      X.fj ((m + 1) • la) ξ 0 (P ^ (m + 1)) x = X.fj la ξ 0 P x ^ (m + 1) := by sorry
