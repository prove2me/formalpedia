-- Prove2me | Theorems.hex_9a.hex_1f.Thm_QAdviceGoodCodes_lemma_A_3
-- name    : QAdviceGoodCodes.lemma_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:35.29748+00:00
-- url     : https://prove2.me/theorems/9a1f61fd-de17-56aa-9fda-10a5a49399a6
-- title:
--   Lemma A.3 (p. 29): Hermite interpolation with Hasse derivatives
-- statement:
--   Let $\mathbb F$ be a field, $s\ge1$, and $\alpha_1,\dots,\alpha_n\in\mathbb F$ distinct. Put $\mu_i(X)=\prod_{i'\ne i}(X-\alpha_{i'})^s$ and let $\eta_i$ be an inverse of $\mu_i$ modulo $(X-\alpha_i)^s$, i.e. $(X-\alpha_i)^s\mid\mu_i\eta_i-1$. Then every $f\in\mathbb F[X]$ of degree $<sn$ satisfies
--   $$f(X)=\sum_{i=1}^n\sum_{j=0}^{s-1}A_{i,j}(X)\,f^{(j)}(\alpha_i),\qquad A_{i,j}(X)=\mu_i(X)(X-\alpha_i)^j\sum_{t=0}^{s-1-j}\eta_i^{(t)}(\alpha_i)(X-\alpha_i)^t,$$
--   with $f^{(j)}$ the $j$-th Hasse derivative.
--
--   Differences from the source:
--   - generalization: 𝔽_q a (finite) field → any field F; reason: the proof is linear algebra over F together with the multiplicity Schwartz-Zippel bound (Lemma A.1), valid over every field; the finite field 𝔽_q is a special case
--   - generalization: η_i := (μ_i)^{-1} mod (X − α_i)^s (the residue) → any polynomial η_i with (X − α_i)^s ∣ μ_i η_i − 1; reason: A_{i,j} uses η_i only through η_i^{(t)}(α_i), t < s, which depend only on η_i mod (X − α_i)^s; the paper's η_i is one such polynomial (it exists since μ_i(α_i) ≠ 0)
-- source:
--   arXiv:2602.09385v2, Lemma A.3, p. 29

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes

set_option autoImplicit false

open Polynomial

namespace QAdviceGoodCodes

/-- **Lemma A.3 (Hermite interpolation)** (arXiv:2602.09385v2, p. 29). Let `F` be a field,
`s ≥ 1`, `α_1, …, α_n ∈ F` distinct, `μ_i(X) = ∏_{i′≠i} (X − α_{i′})^s` and let `η_i` be the inverse
of `μ_i` modulo `(X − α_i)^s` (any polynomial with `μ_i η_i ≡ 1 mod (X − α_i)^s`). Then every
`f ∈ F[X]` of degree `< sn` satisfies `f = ∑_i ∑_{j<s} A_{i,j}(X) f^{(j)}(α_i)` with
`A_{i,j}(X) = μ_i(X)(X − α_i)^j ∑_{t=0}^{s−1−j} η_i^{(t)}(α_i)(X − α_i)^t`. -/
theorem lemma_A_3 (F : Type) [Field F] (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) (η : Fin n → F[X])
    (hη : ∀ i, (X - C (α i)) ^ s ∣ hermMu s α i * η i - 1) (f : F[X])
    (hf : f ∈ degreeLT F (s * n)) :
    f = ∑ i, ∑ j : Fin s, hermA s α η i j * C ((hasseDeriv (j : ℕ) f).eval (α i)) := by sorry

end QAdviceGoodCodes
