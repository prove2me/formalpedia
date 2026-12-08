-- Prove2me | Theorems.hex_61.hex_22.Thm_WangWildeExactCost_proposition_12
-- name    : WangWildeExactCost.proposition_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:00.09163+00:00
-- url     : https://prove2.me/theorems/6122184e-fe74-5878-90a6-2e2c72f8c7a3
-- title:
--   Proposition 12 (Normalization) — $E_\kappa(\mathrm{id}^M)=\log_2M$ and $E_\kappa(N)\le\min\{\log_2d_A,\log_2d_B\}$
-- statement:
--   (105) For the noiseless channel $\mathrm{id}^M$ with $d_A=d_B=M\ge1$, $E_\kappa(\mathrm{id}^M)=\log_2M$.
--
--   (106) For every finite-dimensional quantum channel $N_{A\to B}$, $E_\kappa(N_{A\to B})\le\min\{\log_2d_A,\log_2d_B\}$.
--
--   Differences from the source:
--   - encoding: finite-dimensional channel with d_A, d_B → Fintype index types A, B; d_A = card A, d_B = card B; reason: same instances
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Proposition 12 (Normalization), p. 11

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)
open scoped ENNReal

namespace WangWildeExactCost

/-- **Proposition 12 (Normalization)** (arXiv:1809.09592v2, p. 11, Eqs. (105)-(106)).
`E_κ(id^M) = log₂ M` for the noiseless channel on `ℂ^M`, and `E_κ(N) ≤ min{log₂ d_A, log₂ d_B}` for
every finite-dimensional channel `N_{A→B}`. -/
theorem proposition_12 :
    (∀ M : ℕ, 1 ≤ M → kappaChannel (fun X : Op (Fin M) => X) = log2E (M : ℝ≥0∞)) ∧
    (∀ {A B : Type} [Fintype A] [Fintype B] (N : Op A → Op B), IsTraceClassChannel N →
      kappaChannel N ≤
        min (log2E (Fintype.card A : ℝ≥0∞)) (log2E (Fintype.card B : ℝ≥0∞))) := by sorry

end WangWildeExactCost
