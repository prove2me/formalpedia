-- Prove2me | Theorems.hex_7d.hex_c1.Thm_OneBitRenyi_lemma_3_1
-- name    : OneBitRenyi.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:08.641229+00:00
-- url     : https://prove2.me/theorems/7dc1accc-db46-5aca-8913-cece8201212b
-- title:
--   Lemma 3.1 — elementary Rényi bounds: monotonicity in $p$, $H_p\le\log\operatorname{rank}$, $H_p\ge H_2$ for $p\le2$
-- statement:
--   Let $\rho$ be a density matrix of rank $q$. (i) $p\mapsto H_p(\rho)$ is nonincreasing on $[0,\infty]$. (ii) $H_p(\rho)\le\log q$ for every $p\in[0,\infty]$. (iii) For every $0\le p\le2$, $H_p(\rho)\ge H_2(\rho)=-\log\mathrm{Tr}(\rho^2)$.
--
--   Differences from the source:
--   - encoding: the order $p\in[0,\infty]$ → `p : ℝ≥0∞` with the endpoint definitions of p. 6; reason: Lean convention; same instances
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Lemma 3.1, p. 7

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi

open Matrix
open scoped ENNReal ComplexOrder

namespace OneBitRenyi

/-- **Lemma 3.1** (elementary Rényi bounds), arXiv:2609.18747v1, p. 7. Let `ρ` be a density matrix
of rank `q`. (i) `p ↦ H_p(ρ)` is nonincreasing on `[0, ∞]`; (ii) `H_p(ρ) ≤ log q` for every
`p ∈ [0, ∞]`; (iii) `H_p(ρ) ≥ H_2(ρ) = −log Tr(ρ²)` for every `0 ≤ p ≤ 2`. -/
theorem lemma_3_1 {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : IsDensity ρ) :
    (∀ p p' : ℝ≥0∞, p ≤ p' → renyi p' ρ ≤ renyi p ρ) ∧
    (∀ p : ℝ≥0∞, renyi p ρ ≤ Real.log (ρ.rank : ℝ)) ∧
    (∀ p : ℝ≥0∞, p ≤ 2 → renyi 2 ρ ≤ renyi p ρ) ∧
    renyi 2 ρ = - Real.log (ρ * ρ).trace.re := by sorry

end OneBitRenyi
