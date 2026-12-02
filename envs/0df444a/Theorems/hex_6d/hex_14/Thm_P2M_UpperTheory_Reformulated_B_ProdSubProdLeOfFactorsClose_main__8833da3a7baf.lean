-- Prove2me | Theorems.hex_6d.hex_14.Thm_P2M_UpperTheory_Reformulated_B_ProdSubProdLeOfFactorsClose_main__8833da3a7baf
-- name    : P2M_UpperTheory_Reformulated_B_ProdSubProdLeOfFactorsClose_main__8833da3a7baf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:21.790153+00:00
-- url     : https://prove2.me/theorems/6d14b462-9e21-5513-83e9-79a2a01598b4
-- title:
--   P2 M Upper Theory Reformulated B Prod Sub Prod Le Of Factors Close main  8833da3a7baf: P2 M Upper Theory Reformulated B Prod Sub Prod Le Of Factors Close main  8833da3a7baf
-- statement:
--   The P2 M Upper Theory Reformulated B Prod Sub Prod Le Of Factors Close main  8833da3a7baf construction uses the P2 M Upper Theory Reformulated B Prod Sub Prod Le Of Factors Close main  8833da3a7baf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FirstStatementE.lean#L3-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FirstStatementE.lean#L3-L41

import Mathlib
import Definitions.hex_68.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FirstStatementE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ProdSubProdLeOfFactorsClose_main__8833da3a7baf.{u_1} :
    ∀ {ι : Type u_1} (ν : Valuation ℂ NNReal) (s : Finset ι) (f g : ι → ℂ) (m : NNReal),
      (∀ i ∈ s, (ν : ℂ → NNReal) (f i) ≤ (1 : NNReal)) →
        (∀ i ∈ s, (ν : ℂ → NNReal) (g i) ≤ (1 : NNReal)) →
          (∀ i ∈ s, (ν : ℂ → NNReal) (f i - g i) ≤ m) →
            (ν : ℂ → NNReal) (∏ i ∈ s, f i) ≤ (1 : NNReal) ∧
              (ν : ℂ → NNReal) (∏ i ∈ s, g i) ≤ (1 : NNReal) ∧ (ν : ℂ → NNReal) (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ m := by sorry

alias «UpperTheory».«Reformulated».«B».«ProdSubProdLeOfFactorsClose».«main».«» := P2M_UpperTheory_Reformulated_B_ProdSubProdLeOfFactorsClose_main__8833da3a7baf
