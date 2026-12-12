-- Prove2me | Theorems.hex_6e.hex_2e.Thm_ExPostPrivacy_whitehouse_proposition_4_2
-- name    : ExPostPrivacy.whitehouse_proposition_4_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:59:07.897106+00:00
-- url     : https://prove2.me/theorems/6e2e2963-0459-5e89-aa98-0a399e8b9740
-- title:
--   Whitehouse Proposition 4.2 — Adaptive Laplace refinement
-- statement:
--   A sensitivity bound $D$ in $\ell_1$ yields pure ex-post cost $D/T_N$ under adaptive sampling of the marked process. The stopped laws are equivalent and the loss equals the difference of the two terminal $\ell_1$ distances divided by the selected time.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Proposition 4.2, p. 8, with the likelihood identity supporting Rogers Lemma A.1

import Definitions.hex_dd.hex_24.Def_ExPostPrivacy_Jumps

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_proposition_4_2 {X : Type} {d : ℕ} (adj : X → X → Prop)
    (f : X → Vec d) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ x x', adj x x' → taxicab (f x - f x') ≤ D)
    (η U : ℝ) (hη : 0 < η) (hU : η ≤ U) (T : Clock d)
    (ht : ∀ n y, η ≤ T.time n y ∧ (T.time n y : ℝ) ≤ U) (s : Stop d) :
    let M := fun x => jumpReport T η U s (f x)
    Certified adj M (fun y => D / whenSeen T y) 0 ∧
    ∀ x x', adj x x' → M x ≪ M x' ∧ M x' ≪ M x ∧
      ∀ᵐ y ∂(M x), logRatio (M x) (M x') y =
        (taxicab (y.2 y.1 - f x') - taxicab (y.2 y.1 - f x)) / whenSeen T y := by sorry

end ExPostPrivacy
