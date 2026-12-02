-- Prove2me | Theorems.hex_70.hex_4c.Thm_APFPaper1_Continuation_cont_prefix_of_sum_and_keep
-- name    : APFPaper1.Continuation.cont_prefix_of_sum_and_keep
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T02:39:30.967207+00:00
-- url     : https://prove2.me/theorems/704ca3dc-6dd5-41af-8925-c3a7714e56dc
-- title:
--   SUM and KEEP imply C3 for whole-word Cont
-- statement:
--   If a whole word belongs to Cont from x, each of its prefixes executes from x and fits the same starting-context budget. The theorem assumes that the calibrated bill sums nonnegative prices over kept records and that appending a fragment retains the earlier kept set. On the original RecordBill data, each distinct record costs ε(g), and the fragment union gives this retention with the billing context g fixed.
-- source:
--   C:\Users\brook\My Drive\__APF Library\Artifacts_2026-11-14_session\astra\sib_v58_publication\source\Theorems\Thm_APFPaper1_Cont_prefix_from_sum_and_keep.lean:109

import Definitions.hex_76.hex_aa.Def_APFPaper1_ContextualEquivalence
import Theorems.hex_9e.hex_67.Thm_APFPaper1_Continuation_cont_prefix
import Theorems.hex_2f.hex_ab.Thm_APFPaper1_Continuation_contHereditary_iff_cont
import Theorems.hex_eb.hex_30.Thm_APFPaper1_Continuation_prefix_closed_iff_hereditary
import Theorems.hex_10.hex_93.Thm_APFPaper1_Continuation_prefixMonotone_of_resource_mono
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
namespace APFPaper1.Continuation
end APFPaper1.Continuation
open APFPaper1.Continuation
universe uC uF uX uR uK
variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {R : Context → Type uR}

theorem APFPaper1.Continuation.cont_prefix_of_sum_and_keep {Rec : Context → Type uK}
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (kept : (g : Context) → WordFrom Frag g → Finset (Rec g))
    (cost : (g : Context) → Rec g → NNReal)
    (hsum : ∀ (g : Context) (w : WordFrom Frag g),
      calibration g (resource g w) = ∑ r ∈ kept g w, cost g r)
    (hkeep : ∀ (g h k : Context) (w : Word Frag g h) (f : Frag h k),
      kept g ⟨h, w⟩ ⊆ kept g ⟨k, w.append (Word.single f)⟩)
    (g : Context) (x : Raw g) (v w : WordFrom Frag g) (hpre : IsPrefix v w)
    (hw : Cont step resource calibration C g x w) : Cont step resource calibration C g x v := by sorry
