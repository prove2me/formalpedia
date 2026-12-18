-- Prove2me | Theorems.hex_6f.hex_a9.Thm_KidneyCore_lemma_6
-- name    : KidneyCore.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:39:38.974825+00:00
-- url     : https://prove2.me/theorems/6fa9b61f-3586-5c2f-b86e-ac99beb6d985
-- title:
--   Lemma 6 — high probability of $R_h$
-- statement:
--   There is one $K(g,p)>0$ such that every three-cycle random compatibility model and every choice of pattern representatives satisfies $\Pr(R_h)\ge1-(|V|+2)^{-4}$ for $h=\lceil K\log(|V|+2)\rceil$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Lemma 6

import Definitions.hex_d3.hex_0c.Def_KidneyCore_RandomCompatibilityModel_Rh

namespace KidneyCore

/-- Lemma 6, arXiv:2602.10725v2, p. 40. -/
theorem lemma_6 :
    ∀ (g : ℕ) (p : ℝ), 0 < g → 0 < p → p ≤ 1 →
      ∃ K : ℝ, 0 < K ∧
        ∀ {Org V Φ Ω : Type*} [Fintype V] [DecidableEq V] [Finite Φ]
          [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
          (M : RandomCompatibilityModel Org V Φ Ω),
          M.HasParameters g p 3 →
          ∀ R : Set (AugmentedPattern M), IsPatternRepresentatives M R →
          M.μ {ω | M.Rh R ω (logarithmicThreshold K (Nat.card V))} ≥
            1 - fourthPowerTail (Nat.card V) := by sorry

end KidneyCore
