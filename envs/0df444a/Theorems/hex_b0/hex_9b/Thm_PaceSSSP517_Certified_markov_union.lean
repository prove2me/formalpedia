-- Prove2me | Theorems.hex_b0.hex_9b.Thm_PaceSSSP517_Certified_markov_union
-- name    : PaceSSSP517.Certified.markov_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:34:27.204033+00:00
-- url     : https://prove2.me/theorems/b09b28e2-e898-4894-a4ef-4944fd6b2222
-- title:
--   Union bound over adaptive rounds
-- statement:
--   Union bound along an adaptive stochastic recursion.
--
--   Let $\mu_0=\delta_{x_0}$ and $\mu_{r+1}$ be obtained from $\mu_r$ by drawing $a\sim\mu_r$, then $b\sim\kappa(a)$, and moving to $f(a,b)$. Let $I_r$ be predicates with $I_0(x_0)$ such that from every state $a$ with $I_r(a)$, the probability under $\kappa(a)$ that $I_{r+1}(f(a,b))$ fails is at most $\delta$. Then
--   $$\Pr_{\mu_r}[\neg I_r]\le r\,\delta .$$
--
--   This is the union bound over rounds in the proof of Theorem 3.6, phrased for the adaptive sampling recursion where each round's kernel depends on the past.
-- source:
--   Sarwan Ali, Adaptive Steps and Certificates for Semi-Streaming Shortest Paths, STOC 2027 submission #517, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/517.pdf, p. 18, Appendix A.5 (union bound over rounds)

import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources

set_option autoImplicit false
open scoped ENNReal NNReal

namespace PaceSSSP517.Certified

theorem markov_union {α β : Type*} (x₀ : α) (κ : α → PMF β) (f : α → β → α)
    (μ : ℕ → PMF α) (h0 : μ 0 = PMF.pure x₀)
    (hs : ∀ r, μ (r + 1) = (μ r).bind (fun a => (κ a).map (f a)))
    (Inv : ℕ → α → Prop) (δ : ℝ≥0∞) (hInv0 : Inv 0 x₀)
    (hstep : ∀ r a, Inv r a → probability (κ a) {b | ¬ Inv (r + 1) (f a b)} ≤ δ) (r : ℕ) :
    probability (μ r) {a | ¬ Inv r a} ≤ r * δ := by sorry

end PaceSSSP517.Certified
