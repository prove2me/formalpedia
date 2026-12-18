-- Prove2me | Theorems.hex_75.hex_05.Thm_QuantileDisclosure_proposition_3_3
-- name    : QuantileDisclosure.proposition_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:18.560989+00:00
-- url     : https://prove2.me/theorems/7505b539-125a-566c-a913-33746cba7991
-- title:
--   Proposition 3.3 — strictly decreasing bin widths
-- statement:
--   Every recursively optimal threshold profile has strictly decreasing consecutive bin widths.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.01066v1, Proposition 3.3, p. 12 (PDF 12)

import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Proposition 3.3 (p. 12). -/
theorem proposition_3_3 (K : ℕ) (hK : 0 < K) (Γ : ℝ) (Q : Fin (K + 1) → ℝ)
    (hQ : IsOptimalProfile K Γ Q) :
    ∀ r : Fin K, ∀ hr : r.1 + 1 < K,
      Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ -
          Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩ >
        Q ⟨r.1 + 2, by omega⟩ - Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ := by sorry

end QuantileDisclosure
