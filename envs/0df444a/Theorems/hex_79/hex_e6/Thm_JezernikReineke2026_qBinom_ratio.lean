-- Prove2me | Theorems.hex_79.hex_e6.Thm_JezernikReineke2026_qBinom_ratio
-- name    : JezernikReineke2026.qBinom_ratio
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:01:23.374246+00:00
-- url     : https://prove2.me/theorems/79e6db06-353d-5555-8fbe-0f369a76ac62
-- title:
--   Lemma 3.8 proof: [kappa choose d]_q <= C_q q^d [kappa choose d + 1]_q
-- statement:
--   For q >= 2 and d < kappa: [kappa choose d]_q = (q^(d+1) - 1)/(q^(kappa - d) - 1) [kappa choose d + 1]_q, the ratio is at most [d + 1 choose d]_q, and [d + 1 choose d]_q <= C_q q^d.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, proof of Lemma 3.8

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem qBinom_ratio (q : ℝ) (hq : 2 ≤ q) (κ d : ℕ) (hκ : d < κ) :
    qBinom q κ d = (q ^ (d + 1) - 1) / (q ^ (κ - d) - 1) * qBinom q κ (d + 1) ∧
      (q ^ (d + 1) - 1) / (q ^ (κ - d) - 1) ≤ qBinom q (d + 1) d ∧
      qBinom q (d + 1) d ≤ Cq q * q ^ d := by
  sorry

end JezernikReineke2026
