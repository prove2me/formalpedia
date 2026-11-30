-- Prove2me | Theorems.hex_72.hex_72.Thm_GlobalTheory_HolDS_form_aeval_of_left_eigen
-- name    : GlobalTheory.HolDS.form_aeval_of_left_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:01:39.059306+00:00
-- url     : https://prove2.me/theorems/7272d1f6-f475-50c7-8c65-d39304367417
-- title:
--   Hol DS: form aeval of left eigen
-- statement:
--   The Hol DS construction uses the form aeval of left eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalStableLeISupEigen.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalStableLeISupEigen.lean#L8-L22

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_f7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalStableLeISupEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HolDS

theorem GlobalTheory.HolDS.form_aeval_of_left_eigen {V : Type} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    (φ : V →ₗ[ℂ] ℂ) (c : ℂ) (h : ∀ v, φ (T v) = c * φ v) (f : Polynomial ℂ) (v : V) :
    φ (Polynomial.aeval T f v) = f.eval c * φ v := by sorry
