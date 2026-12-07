-- Prove2me | Theorems.hex_4d.hex_97.Thm_QTimeLock_corollary_5_5
-- name    : QTimeLock.corollary_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:04.297966+00:00
-- url     : https://prove2.me/theorems/4d97c849-17b0-56fa-8164-e4bb4ccc4b08
-- title:
--   Corollary 5.5 — $\lambda$-fold repetition: all pairs recovered with probability $\le\beta^\lambda_{r,p,\varepsilon,N}$
-- statement:
--   Let the unitaries satisfy the assumption of Lemma 5.4: $\{U_a\}\subset U(2^n)$ with $|\langle x|U_a^\dagger U_{a'}|x'\rangle|\le\varepsilon$ for distinct pairs. Consider $\lambda$ independent copies of experiment $G$, with independent uniform $(a_i,x_i)$ and independent random oracles $H_i:\{0,1\}^k\times\{0,1\}^n\to\{0,1\}^\lambda$.
--
--   A computationally unbounded adversary receives all challenge states and tags $|z_i\rangle\otimes U_{a_i}|x_i\rangle$, $z_i=H_i(a_i,x_i)$. It makes $r$ rounds of at most $p$ parallel queries to each $H_i$, with arbitrary joint quantum computation across the copies, and outputs a candidate pair $(a'_i,x'_i)$ for each $i\in[\lambda]$. Then
--   $$\Pr\big[(a'_i,x'_i)=(a_i,x_i)\ \text{for every }i\in[\lambda]\big]\ \le\ \beta_{r,p,\varepsilon,N}^{\lambda},$$
--   where $\beta_{r,p,\varepsilon,N}=\frac1N+2r\sqrt{\frac{1+(p-1)\varepsilon}{N}}$ is the right-hand side of Equation (7) and $N=2^k$.
--
--   This product bound is the hiding guarantee for the tuple $(a_1,x_1,\dots,a_\lambda,x_\lambda)$ used in the security proof (Lemma 5.6).
--
--   Differences from the source:
--   - reading: 'Theorem 5.4' → Lemma 5.4; reason: the paper prints every environment as 'Theorem'
--   - reading: a computationally unbounded adversary making r rounds of at most p parallel queries to each H_i → QAdv (isometry, r query layers each followed by an arbitrary unitary, final POVM) with at most p calls to each H_i per layer; reason: arbitrary joint computation, workspace and measurements are covered by purification and deferred measurement; each call names one oracle (Section 2.1); the oracle each call names is fixed per layer and does not depend on measurement outcomes (the O_H^{⊗p} reading of Section 2.1)
--   - generalization: 0 < p (Lemma 5.4, whose experiment the corollary repeats) → any p : ℕ, p = 0 included; reason: an adversary with at most 0 calls per layer makes no queries, so it is an r = 0, p = 1 adversary, whose bound 1/N is at most β_{r,0,ε,N}; for p ≥ 1 the statement is the source's
--   - encoding: H_i : {0,1}^k × {0,1}^n → {0,1}^λ → H_i on bit strings indexed by Fin k ⊕ Fin n (the concatenation a‖x); reason: a pair (a, x) is the bit string a‖x; same function space
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 20, Corollary 5.5

import Mathlib
import Definitions.hex_98.hex_e8.Def_QTimeLock_Experiments

set_option autoImplicit false

namespace QTimeLock

/-- **Corollary 5.5** (arXiv:2609.38894v1, p. 20). Under the assumption of Lemma 5.4 on the
unitaries, consider `λ` independent copies of experiment `G`, with independent `(aᵢ, xᵢ)` and random
oracles `H_i`. A computationally unbounded adversary receives all challenge states and tags, makes `r`
rounds of at most `p` parallel queries to each `H_i` with arbitrary joint quantum computation across
the copies, and outputs a candidate pair `(a'ᵢ, x'ᵢ)` for each `i ∈ [λ]`. Then
`Pr[(a'ᵢ, x'ᵢ) = (aᵢ, xᵢ) for every i ∈ [λ]] ≤ β_{r,p,ε,N}^λ`, where `β_{r,p,ε,N}` is the right-hand
side of Equation (7) and `N = 2^k`. -/
theorem corollary_5_5 {k n lam : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (hU : ∀ a, IsUnitary (U a)) (ε : ℝ) (hε : OverlapLE U ε) (p r : ℕ)
    (A : QAdv (tagSpecRep k n lam) (Fin lam → (Fin lam → ZMod 2) × Qb (Fin n))
      (Fin lam → Pairs k n) r)
    (hA : A.WidthEachLE p) :
    gameRep U A ≤ beta r p ε ((2 : ℝ) ^ k) ^ lam := by sorry

end QTimeLock
