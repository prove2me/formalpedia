-- Prove2me | Theorems.hex_57.hex_2b.Thm_UnionShapley_proposition_9
-- name    : UnionShapley.proposition_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:45.066551+00:00
-- url     : https://prove2.me/theorems/572bdeac-cc98-520e-85de-140ae9694a06
-- title:
--   Proposition 9 — Null Player removes disjoint dividends and group-size dependence
-- statement:
--   A group value satisfies Linearity, Symmetry, and Null Player if and only if it is a weighted sum of precisely the dividends intersecting the assessed coalition, with weights depending only on dividend size and intersection size.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 9, p. 11 (PDF 11)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 9; `p t q` stands for `p^q_t`. -/
theorem proposition_9 (φ : GroupValue) :
    (GroupLinearity φ ∧ GroupSymmetry φ ∧ GroupNullPlayer φ) ↔
      ∀ N : Finset ℕ, ∃ p : ℕ → ℕ → ℝ,
        ∀ (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
          φ N v S = ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty),
            p T.card (S ∩ T).card * dividend v T := by sorry

end UnionShapley
