-- Prove2me | Theorems.hex_b7.hex_84.Thm_GlobalTheory_DiscEval_Tends_tendsto
-- name    : GlobalTheory.DiscEval.Tends.tendsto
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:53:56.006496+00:00
-- url     : https://prove2.me/theorems/b7848762-4727-5c95-bf19-aaea4c8b24cc
-- title:
--   Tends: tendsto
-- statement:
--   The Tends construction uses the tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUniqueIsEval.lean#L69-L78

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}

theorem GlobalTheory.DiscEval.Tends.tendsto {F : Type*} [NormedField F] (ψ : B →+* F) (hψ : ∀ z, ‖ψ (i z)‖ ≤ 1) (hp : ‖(p : F)‖ < 1)
    {s : ℕ → B} {y : B} (h : Tends p i s y) : Filter.Tendsto (fun n => ψ (s n)) Filter.atTop (nhds (ψ y)) := by sorry
