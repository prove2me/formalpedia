-- Prove2me | Theorems.hex_ae.hex_18.Thm_GlobalTheory_RootProductCoeffBound_coeff_prod_X_sub_C_norm_le
-- name    : GlobalTheory.RootProductCoeffBound.coeff_prod_X_sub_C_norm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:00:45.896105+00:00
-- url     : https://prove2.me/theorems/ae18e22a-eb55-59c4-a9fa-77e237e11115
-- title:
--   Root Product Coeff Bound: coeff prod X sub C norm le
-- statement:
--   The Root Product Coeff Bound construction uses the coeff prod X sub C norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffProdXSubCNormLe.lean#L7-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffProdXSubCNormLe.lean#L7-L44

import Mathlib
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdXSubCNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RootProductCoeffBound
open Polynomial

theorem GlobalTheory.RootProductCoeffBound.coeff_prod_X_sub_C_norm_le {K : Type} [NormedField K] [IsUltrametricDist K]
    (θ : ℝ) (h0 : (0 : ℝ) ≤ θ) (h1 : θ ≤ (1 : ℝ)) (S : Finset K)
    (hS : ∀ x ∈ S, ‖x‖ ≤ θ) (a : ℕ) :
    ‖Polynomial.coeff (∏ x ∈ S, (Polynomial.X - (Polynomial.C : K → Polynomial K) x)) a‖
      ≤ θ ^ (Finset.card S - a) := by sorry
