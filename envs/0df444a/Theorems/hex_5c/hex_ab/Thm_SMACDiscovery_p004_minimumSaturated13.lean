-- Prove2me | Theorems.hex_5c.hex_ab.Thm_SMACDiscovery_p004_minimumSaturated13
-- name    : SMACDiscovery.p004_minimumSaturated13
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:54:13.452138+00:00
-- url     : https://prove2.me/theorems/5cab06e1-3c96-5883-8ee9-bf0cfcee49c8
-- title:
--   SMAC 004　最小飽和3点共線回避問題
-- statement:
--   13×13で全傾きの直線を対象に、11点以下の飽和配置が存在しないことを問う。OEISに掲載された12点の上界と合わせれば、証明時に厳密値が定まる。
-- source:
--   SMAC数学探索計画、2026-12-02、第1節 No.4。 https://oeis.org/A277433 https://leapsinbounds.org/constants/#no-three-in-line https://prove2.me/my-missions/7a2859b3-9c87-4611-9342-d6ecbdc38882

import Mathlib

namespace SMACDiscovery

theorem p004_minimumSaturated13 :
  let col : (Fin 13 × Fin 13) → (Fin 13 × Fin 13) → (Fin 13 × Fin 13) → Prop :=
    fun a b c => ((b.1.val : ℤ) - a.1.val) * ((c.2.val : ℤ) - a.2.val) =
      ((b.2.val : ℤ) - a.2.val) * ((c.1.val : ℤ) - a.1.val)
  ¬ ∃ s : Finset (Fin 13 × Fin 13), s.card ≤ 11 ∧
    (∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c → ¬ col a b c) ∧
    ∀ p, p ∉ s → ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ col a b p := by sorry

end SMACDiscovery
