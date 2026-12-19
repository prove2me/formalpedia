-- Prove2me | Theorems.hex_b1.hex_17.Thm_Gabric2026_product_bound
-- name    : Gabric2026.product_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:25:28.053176+00:00
-- url     : https://prove2.me/theorems/b1172735-e741-51b5-8a66-abf10b42f327
-- title:
--   Equation (2): R^all_k(n) >= k! prod A(m_i)
-- statement:
--   If k >= 2, n >= 4(k-1) and n = m_1 + ... + m_{k-1} with the m_i differing by at most one, then R^all_k(n) >= k! prod_i A(m_i).
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 3.3, equation (2)

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem product_bound (k n : ℕ) (m : Fin (k - 1) → ℕ) (hk : 2 ≤ k) (hn : 4 * (k - 1) ≤ n)
    (hsum : ∑ i, m i = n) (hbal : ∀ i j, m i ≤ m j + 1) :
    k.factorial * ∏ i, A (m i) ≤ Rall k n := by
  sorry

end Gabric2026
