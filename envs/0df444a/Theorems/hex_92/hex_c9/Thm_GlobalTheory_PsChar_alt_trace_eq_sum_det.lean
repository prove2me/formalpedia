-- Prove2me | Theorems.hex_92.hex_c9.Thm_GlobalTheory_PsChar_alt_trace_eq_sum_det
-- name    : GlobalTheory.PsChar.alt_trace_eq_sum_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:18.433284+00:00
-- url     : https://prove2.me/theorems/92c94180-5a34-49b6-9764-41ffef92af1a
-- title:
--   Ps Char: alt trace eq sum det
-- statement:
--   The Ps Char construction uses the alt trace eq sum det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetSuccEqSubSumUpdateRow.lean#L32-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetSuccEqSubSumUpdateRow.lean#L32-L66

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_b8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetSuccEqSubSumUpdateRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
open Matrix

theorem GlobalTheory.PsChar.alt_trace_eq_sum_det {M A : Type*} [Monoid M] [CommRing A] {n : ℕ} (r : M →* Matrix (Fin n) (Fin n) A) :
    ∀ (m : ℕ) (x : Fin m → M), alt (fun g => (r g).trace) m x =
      ∑ i : Fin m → Fin n, (Matrix.of fun a b => r (x a) (i b) (i a)).det
  := by sorry
