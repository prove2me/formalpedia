-- Prove2me | Theorems.hex_ce.hex_1a.Thm_ShapiroKaramataAczelVascGeometry_all_N_chebyshev_monotone_rearrangement_identity
-- name    : ShapiroKaramataAczelVascGeometry.all_N_chebyshev_monotone_rearrangement_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:44.516133+00:00
-- url     : https://prove2.me/theorems/ce1a79e4-9df7-5cdd-9246-487ff6e471e6
-- title:
--   All N chebyshev monotone rearrangement identity: **Theorem 11** (`all_N_chebyshev_monotone_rearrangement_identity`):
-- statement:
--   **Theorem 11** (`all_N_chebyshev_monotone_rearrangement_identity`):
--       Universal all-`N` Chebyshev sum identity:
--       `N * ∑ a_i*b_i - (∑ a_i)*(∑ b_i) = ∑_{1 ≤ i < j ≤ N} (a_i - a_j)*(b_i - b_j)`,
--       certifying nonnegativity for similarly ordered sequences and nonpositivity for oppositely ordered sequences.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.all_N_chebyshev_monotone_rearrangement_identity` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L445-L498

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.all_N_chebyshev_monotone_rearrangement_identity (a b : Nat → Int) (N : Nat) :
    (N : Int) * sum1 (fun i => a i * b i) N - sum1 a N * sum1 b N
      = sumPairs (fun i j => (a i - a j) * (b i - b j)) N ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → 0 ≤ (a i - a j) * (b i - b j)) →
      sum1 a N * sum1 b N ≤ (N : Int) * sum1 (fun i => a i * b i) N) ∧
    ((∀ i j, 1 ≤ i → i < j → j ≤ N → (a i - a j) * (b i - b j) ≤ 0) →
      (N : Int) * sum1 (fun i => a i * b i) N ≤ sum1 a N * sum1 b N) := by sorry
