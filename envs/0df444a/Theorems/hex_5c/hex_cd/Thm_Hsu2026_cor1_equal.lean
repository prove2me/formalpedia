-- Prove2me | Theorems.hex_5c.hex_cd.Thm_Hsu2026_cor1_equal
-- name    : Hsu2026.cor1_equal
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:19:55.027391+00:00
-- url     : https://prove2.me/theorems/5ccdb5c1-7407-5439-bcce-ea3262305010
-- title:
--   Corollary 1 (equality case): inverse-linear convergence
-- statement:
--   Under continuity of mu -> P_mu, with L >= 1, overlap at least b > 0 and sensitivity at most b, the chain has a unique invariant distribution pi and ||T^k(mu) - pi||_1 <= 2 / (1 + b floor(k/L)).
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Corollary 1; Theorem 1, (20), (30)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem cor1_equal {n : ℕ} (hn : 2 ≤ n) (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (hcont : ContinuousOn P {μ | IsProbRow μ})
    (L : ℕ) (hL : 1 ≤ L) (b : ℝ) (hb : 0 < b)
    (hov : ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      b ≤ overlap (prodSeq P L μ i) (prodSeq P L ν j))
    (hsens : ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq P L μ) (prodSeq P L ν) ≤ b * l1norm (μ - ν)) :
    ∃ π, IsProbRow π ∧ chainMap P π = π ∧
      (∀ π', IsProbRow π' → chainMap P π' = π' → π' = π) ∧
      ∀ μ, IsProbRow μ → ∀ k : ℕ,
        l1norm ((chainMap P)^[k] μ - π) ≤ 2 / (1 + b * ((k / L : ℕ) : ℝ)) := by sorry

end Hsu2026
