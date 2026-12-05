-- Prove2me | Theorems.hex_b5.hex_5b.Thm_MindUpload_ClosedLoop_neuralContrastIdentifiable_iff_sharedBodyPath
-- name    : MindUpload.ClosedLoop.neuralContrastIdentifiable_iff_sharedBodyPath
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T10:34:32.882387+00:00
-- url     : https://prove2.me/theorems/b55bc54e-68cf-5050-8b44-070cde722157
-- title:
--   Which neural-model contrasts can be recovered from an incomplete crossed body benchmark?
-- statement:
--   A simulation benchmark crosses neural configurations with body conditions. A body condition can encode both the body model and a fixed environment, and not every combination needs to have been tested. Assume an exact additive model on one integer score scale, $Y_{ij}=a_i+b_j$, with no interaction term or observation noise. Two assignments of the factors are observationally equivalent if their scores agree for every tested pair $(i,j)$.
--
--   Connect two neural configurations when at least one body condition was tested with both of them. Prove that the neural contrast $a_p-a_q$ is the same in all observationally equivalent assignments if and only if there is a finite path from $p$ to $q$ in this shared-body graph (allowing the zero-length path). Different edges may use different conditions. The result applies to the design of an incomplete crossed benchmark, not to already aggregated scores. It does not establish additivity, identify a physiological mechanism, or infer effects in a nonlinear feedback model.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation

namespace MindUpload.ClosedLoop

def sharedBody {N B : Type*} (tested : N → B → Prop) (u v : N) : Prop :=
  ∃ b, tested u b ∧ tested v b

end MindUpload.ClosedLoop

namespace MindUpload.ClosedLoop

theorem neuralContrastIdentifiable_iff_sharedBodyPath
    {N B : Type*} (tested : N → B → Prop) (p q : N) :
    (∀ (a a' : N → ℤ) (b b' : B → ℤ),
      (∀ i j, tested i j → a i + b j = a' i + b' j) →
      a p - a q = a' p - a' q) ↔
    Relation.ReflTransGen (sharedBody tested) p q := by sorry
end MindUpload.ClosedLoop
