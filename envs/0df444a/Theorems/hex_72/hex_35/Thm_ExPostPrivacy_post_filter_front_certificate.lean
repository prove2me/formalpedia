-- Prove2me | Theorems.hex_72.hex_35.Thm_ExPostPrivacy_post_filter_front_certificate
-- name    : ExPostPrivacy.post_filter_front_certificate
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:30:56.926168+00:00
-- url     : https://prove2.me/theorems/723578f4-cca6-5718-bb2e-4fa819ab6da1
-- title:
--   Tail certificate for a bounded ex-post filter
-- statement:
--   Under the admission and local charge conditions of the ex-post filter, the first $m$ masked responses and requests satisfy the strict privacy-loss tail certificate at the constant cap $E$, with failure probability at most $D$. This claim concerns the Radon–Nikodym derivative of the masked finite transcript, including refusal markers.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 5.2. Supporting result for the textbook formulation.

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open PrivInfoHier.Main MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ExPostPrivacy

theorem post_filter_front_certificate {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (b : Rate R Y) (E D : ℝ) (he : 0 < E) (hd : 0 ≤ D) (m : ℕ) :
    let g : Gate R Y := fun n w => paid c n w < E ∧ quote b n w ≤ D
    (∀ n < m, ∀ w, allowed g n w →
      Certified adj ((P.rule n (context n w)).law) (c.val n (context n w)) (b.val n (context n w)) ∧
      ∀ y, paid c n w + c.val n (context n w) y ≤ E) →
    Certified adj
      (fun x => (output P A g x).map (fun w (i : Fin m) => w i.val))
      (fun _ => E) D := by sorry

end ExPostPrivacy
