-- Prove2me | Theorems.hex_97.hex_9b.Thm_GlobalTheory_T_heckeTq_semisimple_cuspForms_gamma1
-- name    : GlobalTheory.T.heckeTq_semisimple_cuspForms_gamma1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:05.997129+00:00
-- url     : https://prove2.me/theorems/979bf0b1-786a-5f85-bfba-a752a9434025
-- title:
--   T: hecke Tq semisimple cusp Forms gamma1
-- statement:
--   The T construction uses the hecke Tq semisimple cusp Forms gamma1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqSemisimpleCuspFormsGamma1Statement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTqSemisimpleCuspFormsGamma1Statement.lean#L8-L9

import Mathlib
import Definitions.hex_83.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqSemisimpleCuspFormsGamma1Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeTq_semisimple_cuspForms_gamma1 : ∀ (N k q : ℕ) (σ : SL(2, ℤ)), 5 ≤ N → 3 ≤ k → q.Prime → ¬ q ∣ N → IsDiam N 1 (q : ZMod N) σ → ∀ (f : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ)) (c : ℂ) (n : ℕ), (fun F => TqF (k : ℤ) q σ F - c • F)^[n] ⇑f = 0 → TqF (k : ℤ) q σ ⇑f = c • ⇑f := by sorry
