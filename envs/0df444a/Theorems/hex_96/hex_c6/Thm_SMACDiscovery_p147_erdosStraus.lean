-- Prove2me | Theorems.hex_96.hex_c6.Thm_SMACDiscovery_p147_erdosStraus
-- name    : SMACDiscovery.p147_erdosStraus
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:51:25.093981+00:00
-- url     : https://prove2.me/theorems/96c64d4c-9595-5be3-8048-cc749d632416
-- title:
--   SMAC 147　Erdős–Straus予想
-- statement:
--   n≥2で、4/nを3つの正の単位分数の和に分解できる。分母の相異性は要求しない。反例はこの命題を反証する。
-- source:
--   SMAC数学探索計画、2026-12-02、第8節 No.147。 https://prove2.me/my-missions/97851c82-7c93-4876-88c0-0c516c30de49

import Mathlib

namespace SMACDiscovery

theorem p147_erdosStraus :
  ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4*x*y*z = n*(x*y + x*z + y*z) := by sorry

end SMACDiscovery
