-- Prove2me | Theorems.hex_6c.hex_23.Thm_GlobalTheory_RootProductCoeffBound_main
-- name    : GlobalTheory.RootProductCoeffBound.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:00:52.227805+00:00
-- url     : https://prove2.me/theorems/6c238ac1-5350-501d-be77-8a1b873cc51e
-- title:
--   Root Product Coeff Bound: main
-- statement:
--   The Root Product Coeff Bound construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffProdXSubCNormLe.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CoeffProdXSubCNormLe.lean#L46-L47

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

theorem GlobalTheory.RootProductCoeffBound.main : ∀ {K : Type} [inst : NormedField K] [IsUltrametricDist K] (θ : ℝ), (0 : ℝ) ≤ θ → θ ≤ (1 : ℝ) → ∀ (S : Finset K), (∀ x ∈ S, ‖x‖ ≤ θ) → ∀ (a : ℕ), ‖Polynomial.coeff (∏ x ∈ S, (Polynomial.X - (Polynomial.C : K → Polynomial K) x)) a‖ ≤ θ ^ (Finset.card S - a) := by sorry
