-- Prove2me | Theorems.hex_85.hex_b4.Thm_APFPaper1_Continuation_subwordHeredity_of_sum_and_keeps
-- name    : APFPaper1.Continuation.subwordHeredity_of_sum_and_keeps
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T02:40:22.414872+00:00
-- url     : https://prove2.me/theorems/85b4dbec-94c9-4125-8f4e-673c55b51623
-- title:
--   SUM, KEEP, AFTER and CAPACITY give W-her
-- statement:
--   With one record type and one nonnegative record-cost function across contexts, SUM, universal KEEP, universal AFTER and nondecreasing capacities imply contiguous-subword heredity for existential Cont admissibility.
--
--   The whole-word bill is calibration(resource(word)); SUM is a finite sum over kept records, not additivity over fragments or equality with the original A2 distinction-cost sum. The author ruling records readings, changes no FOUNDATION_INPUTS, and leaves the hypotheses in Lean. No physical realization or unconditional C1/C3/W-her is certified. KEEP and AFTER are quantified over all typed words/fragments, without an admitted-execution guard. The author call says admitted steps; the Lean hypothesis is stronger and stays explicit. AFTER is a structural record inclusion, stronger than the numerical bill inequality. CAPACITY is also separate and compares source to intermediate context budgets along every typed word. No Max or additive-fragment-load assumption is present.
-- source:
--   C:\Users\brook\My Drive\__APF Library\Artifacts_2026-11-14_session\astra\sib_v58_publication\source\Theorems\Thm_APFPaper1_Cont_prefix_from_sum_and_keep.lean:177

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











/-! ### Contiguous subwords -/

theorem APFPaper1.Continuation.subwordHeredity_of_sum_and_keeps {Rec : Type uK}
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (kept : (g : Context) → WordFrom Frag g → Finset Rec) (cost : Rec → NNReal)
    (hsum : ∀ (g : Context) (w : WordFrom Frag g),
      calibration g (resource g w) = ∑ r ∈ kept g w, cost r)
    (hkeep : ∀ (g h k : Context) (w : Word Frag g h) (f : Frag h k),
      kept g ⟨h, w⟩ ⊆ kept g ⟨k, w.append (Word.single f)⟩)
    (hafter : ∀ (g h k : Context) (f : Frag g h) (w : Word Frag h k),
      kept h ⟨k, w⟩ ⊆ kept g ⟨k, Word.cons f w⟩)
    (hcap : ∀ (g a : Context), Word Frag g a → C g ≤ C a) :
    SubwordHeredity (Cont step resource calibration C)
      (fun g h M => ∃ x : Raw g, Cont step resource calibration C g x ⟨h, M⟩) := by sorry
