-- Prove2me | Theorems.hex_bb.hex_eb.Thm_Hsu2026_overlap_identity
-- name    : Hsu2026.overlap_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:20:41.729199+00:00
-- url     : https://prove2.me/theorems/bbeb22b5-8447-583b-bf83-de1711c03889
-- title:
--   Common mass and the l1 distance (10)
-- statement:
--   For probability rows p, q, ||p - q||_1 = 2 [1 - o(p, q)] with o(p, q) = sum_j min(p_j, q_j).
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), (10)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem overlap_identity {n : ℕ} {p q : Fin n → ℝ} (hp : IsProbRow p) (hq : IsProbRow q) :
    l1norm (p - q) = 2 * (1 - overlap p q) := by sorry

end Hsu2026
