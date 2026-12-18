-- Prove2me | Theorems.hex_87.hex_54.Thm_ProperEqExtensive_lemma_3_6
-- name    : ProperEqExtensive.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:00.935975+00:00
-- url     : https://prove2.me/theorems/87545970-ee04-5021-9eee-f9efd90879da
-- title:
--   Lemma 3.6 — an unsolvable Partition instance forces y* ≤ ε (corrected: for sufficiently small ε)
-- statement:
--   In the Partition game, if $w$ has no Partition solution, then there is $\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ and every $\varepsilon$-proper equilibrium with expected points $(t^*,z^*,y^*)$, $y^*\le\varepsilon$.
--
--   Differences from the source:
--   - correction: for every ε-proper equilibrium (any ε) → there is ε₀ > 0 such that the claim holds for all ε ∈ (0, ε₀]; reason: the proof concludes "for sufficiently small ε"; for w = (1) and ε = 0.55 the profile λ1 ∝ (1, 0.55, 0.3025) on ((0,1), ⊥, (0,−1)), y* = 1/1.55 ≈ 0.645 is a 0.55-proper equilibrium with y* > ε
--   - reading: (t*, z*, y*) an ε-proper equilibrium → the expected points of a fully mixed ε-proper equilibrium of the represented normal-form game; reason: as in Lemma 3.5
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Lemma 3.6, p. 9 (PDF 11)

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Lemma 3.6, p. 9 (PDF 11) (corrected: for sufficiently small `ε`, as in
its proof): in the Partition game, if the Partition instance `w` has no solution, then there is
`ε₀ > 0` such that every `ε`-proper equilibrium `(t*, z*, y*)` with `0 < ε ≤ ε₀` has `y* ≤ ε`. -/
theorem lemma_3_6 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (hsol : ¬ HasPartition w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ π : ∀ i, ↥((partGame w V0).V i) → ℝ, (partGame w V0).toNF.IsEpsProperEq ε π →
        partY ((partGame w V0).expect π) ≤ ε := by sorry

end ProperEqExtensive
