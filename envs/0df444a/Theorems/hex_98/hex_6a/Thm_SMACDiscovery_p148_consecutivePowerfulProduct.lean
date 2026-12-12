-- Prove2me | Theorems.hex_98.hex_6a.Thm_SMACDiscovery_p148_consecutivePowerfulProduct
-- name    : SMACDiscovery.p148_consecutivePowerfulProduct
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:51:25.365156+00:00
-- url     : https://prove2.me/theorems/986a28b8-376d-5120-a82e-3b18fe63b82b
-- title:
--   SMAC 148　Erdős問題#137
-- statement:
--   少なくとも3個の連続する正整数の積について、どの素因数も二乗でその積を割る例の存在を問う。
-- source:
--   SMAC数学探索計画、2026-12-02、第8節 No.148。 https://www.erdosproblems.com/137 https://prove2.me/my-missions/68283a02-a8f0-44b6-99cc-c3ccac1888da

import Mathlib

namespace SMACDiscovery

theorem p148_consecutivePowerfulProduct :
  ∃ a k : ℕ, 0 < a ∧ 3 ≤ k ∧
    ∀ p : ℕ, p.Prime → p ∣ (∏ i ∈ Finset.range k, (a+i)) →
      p^2 ∣ (∏ i ∈ Finset.range k, (a+i)) := by sorry

end SMACDiscovery
