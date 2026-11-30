-- Prove2me | Theorems.hex_80.hex_fe.Thm_UpperTheory_Esk_UnipotentIntegrandLemmas_haar_Icc
-- name    : UpperTheory.Esk.UnipotentIntegrandLemmas.haar_Icc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:05.092736+00:00
-- url     : https://prove2.me/theorems/80fef633-0857-5716-804c-29ed9b8ef26f
-- title:
--   Unipotent Integrand Lemmas: haar Icc
-- statement:
--   The Unipotent Integrand Lemmas construction uses the haar Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HaarIcc.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HaarIcc.lean#L8-L27

import Mathlib
import Definitions.hex_d0.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HaarIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentIntegrandLemmas

theorem UpperTheory.Esk.UnipotentIntegrandLemmas.haar_Icc (m : Measure ℝ) (hinv : ∀ c : ℝ, ∀ S : Set ℝ, MeasurableSet S → m ((fun x => c + x) ⁻¹' S) = m S)
    (a0 ℓ : ℝ) (hℓ : 0 < ℓ) (hfin : m (Set.Icc a0 (a0 + ℓ)) ≠ ⊤) :
    ∃ R : ℝ, ∀ a c : ℝ, a ≤ c → (m (Set.Icc a c)).toReal = R * (c - a) := by sorry
