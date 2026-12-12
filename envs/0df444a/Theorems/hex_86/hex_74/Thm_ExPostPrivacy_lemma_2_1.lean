-- Prove2me | Theorems.hex_86.hex_74.Thm_ExPostPrivacy_lemma_2_1
-- name    : ExPostPrivacy.lemma_2_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:03:37.812915+00:00
-- url     : https://prove2.me/theorems/867425e1-ec87-5967-94e0-d9ca99b49eca
-- title:
--   Lemma 2.1 — Laplace noise at inverse scale
-- statement:
--   For a vector query of $\ell_1$ sensitivity at most $D\ge 0$ and $\varepsilon>0$, adding independent Laplace noise of scale $1/\varepsilon$ to each coordinate gives pure $D\varepsilon$-DP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Definition 2.2 and Lemma 2.1, p. 4

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory

namespace ExPostPrivacy

theorem lemma_2_1 {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (ε D : ℝ) (hε : 0 < ε) (hD : 0 ≤ D)
    (hf : ∀ x x', adj x x' → ∑ i, |f x i - f x' i| ≤ D) :
    ContinualCounting.IsApproxDP adj
      (fun x => (Measure.pi fun _ : Fin d => PrivLearn.Generic.laplace (1 / ε)).map
        (fun z => f x + z)) (D * ε) 0 := by sorry

end ExPostPrivacy
