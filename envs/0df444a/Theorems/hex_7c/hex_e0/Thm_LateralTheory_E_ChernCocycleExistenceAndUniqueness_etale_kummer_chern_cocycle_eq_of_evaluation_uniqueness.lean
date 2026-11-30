-- Prove2me | Theorems.hex_7c.hex_e0.Thm_LateralTheory_E_ChernCocycleExistenceAndUniqueness_etale_kummer_chern_cocycle_eq_of_evaluation_uniqueness
-- name    : LateralTheory.E.ChernCocycleExistenceAndUniqueness.etale_kummer_chern_cocycle_eq_of_evaluation_uniqueness
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:46.504245+00:00
-- url     : https://prove2.me/theorems/7ce0239b-9dcf-50dd-8ee1-548fadeb1b3b
-- title:
--   Chern Cocycle Existence And Uniqueness: etale kummer chern cocycle eq of evaluation uniqueness
-- statement:
--   The Chern Cocycle Existence And Uniqueness construction uses the etale kummer chern cocycle eq of evaluation uniqueness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassSpecialization.lean#L50-L66

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleExistenceAndUniqueness
open LateralTheory.E.CupProductRingLaws

theorem LateralTheory.E.ChernCocycleExistenceAndUniqueness.etale_kummer_chern_cocycle_eq_of_evaluation_uniqueness (hU : EtaleKummerChernCocycleEvaluationsUnique) (q : ℕ) [NeZero q] {E : Spc} (L : E ⟶ ofCat (glCat 1)) (hq : Inv q E)
    (γ γ' : Cocycle ((chains (ZMod q)).obj E) (res _ (tw q 1)) 2) (h : IsEtaleFirstChernClassCocycle q L γ) (h' : IsEtaleFirstChernClassCocycle q L γ') :
    γ = γ' := by sorry
