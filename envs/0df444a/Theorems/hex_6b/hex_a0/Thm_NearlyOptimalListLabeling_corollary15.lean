-- Prove2me | Theorems.hex_6b.hex_a0.Thm_NearlyOptimalListLabeling_corollary15
-- name    : NearlyOptimalListLabeling.corollary15
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:00:57.952618+00:00
-- url     : https://prove2.me/theorems/6ba0b388-ce6e-594b-8352-7aefd7689b1e
-- title:
--   Corollary 15 — conditional moments along an insertion path
-- statement:
--   Draw one uniformly random insertion independently of the See-Saw choices. Extend its stopped increments by zero after its path ends. At each level $i$ through the depth bound,
--   $$
--   \mathbb E[\widehat{\Delta}_i^2\mid\widehat{\Delta}_{<i}]
--   \le \frac{100k_{\max}}{\beta}
--           \mathbb E[\widehat{\Delta}_i\mid\widehat{\Delta}_{<i}]+2^{-k_{\max}}
--   $$
--   almost surely.
--
--   The conditioning is on earlier stopped increments of the same random path.
--
--   **Formalization note.** The law uses a uniform insertion from a fixed nonempty, admissible prefix and zero-based levels through the integer depth bound. At and beyond the leaf the increments are zero. Earlier increments are determined by the earlier windows and routing sides, as these are fixed by the subsequent child episode.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.2, pp. 15–16. https://arxiv.org/pdf/2405.00807v1#page=16

import Definitions.hex_d8.hex_c8.Def_NearlyOptimalListLabeling_History
import Definitions.hex_d1.hex_2c.Def_NearlyOptimalListLabeling_Concentration

namespace NearlyOptimalListLabeling

theorem corollary15 (a b : ℝ) (hb : 0 < b) (hab : 100 * b ≤ a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let p : Tuning := ⟨m / 2, a, b⟩
      let levels : ℕ := ⌊2 * logSize p.n⌋₊
      ∀ (leaf : LeafRule) (initial inserts : List ℕ)
        (hinput : Execution.AdmissibleInput m initial inserts) (hne : 0 < inserts.length),
        SecondMomentDrift (PathSample.measure p leaf m initial inserts hne)
          (fun (i : Fin levels) sample => sample.stoppedDriftAt p i.val)
          (100 * p.maxScale / p.beta) ((1 / 2 : ℝ) ^ p.maxScale) := by sorry

end NearlyOptimalListLabeling
