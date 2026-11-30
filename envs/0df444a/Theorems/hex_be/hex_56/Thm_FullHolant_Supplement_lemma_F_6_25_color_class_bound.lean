-- Prove2me | Theorems.hex_be.hex_56.Thm_FullHolant_Supplement_lemma_F_6_25_color_class_bound
-- name    : FullHolant.Supplement.lemma_F_6_25_color_class_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:19:02.725135+00:00
-- url     : https://prove2.me/theorems/be56f3e2-1acb-5c6c-8e6f-cf4b18574177
-- title:
--   Lemma F.6.25 (proof) — a color class of $Z^{\mathrm{cyc}}_f$ facing a nonempty class has at most two vertices
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ be nonzero, say $F(x^0)\ne0$, and let $\Phi\subseteq\mathbb C$ contain two distinct phases. For distinct variables $p,q$, a phase $s$ and a string $x$, write the phase contraction (Equation (F.26)) as
--   $$c^{s}_{pq}(x)=F(x_{p,q\leftarrow0})-s\,F(x_{p,q\leftarrow1}).$$
--   Let $p,q,r,b$ be variables with $p\ne q$ and $r,b\notin\{p,q\}$. Assume:
--
--   1. **(Lemma F.6.24)** there is a map $\sigma$ such that every nonzero contraction $c^s_{pq}$, $s\in\Phi$, has support exactly the matching coset $\{x : x_a=x_{\sigma(a)}\text{ for every }a\notin\{p,q\}\}$;
--   2. **(zero edges)** $b$ is adjacent in $Z^{\mathrm{cyc}}_f$ to each of $p,q,r$, that is, every supported string satisfies
--   $$x_p\ne x_b,\qquad x_q\ne x_b,\qquad x_r\ne x_b .$$
--
--   Then these hypotheses are contradictory. Hence, in the complete bipartite components of $Z^{\mathrm{cyc}}_f$, a color class opposite a nonempty class has at most two vertices.
--
--   This is the first step of the proof of Lemma F.6.25, which shows that $Z^{\mathrm{cyc}}_f=\emptyset$ when the arity is at least six. It reduces the components of $Z^{\mathrm{cyc}}_f$ to the shapes $1+1$, $2+1$ and $2+2$.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$. Strings on the residual variables are represented by full strings whose coordinates $p,q$ are overwritten. The paper's "some phase contraction on $p,q$ would be nonzero" is derived here from $F\ne0$ and two phases, rather than assumed.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.25 ('Each color class has size at most two: if one contained p, q, r and the other b, some phase contraction on p, q would be nonzero. Its matching support contains the all-zero residual string, contradicting the forced disequality x_r ≠ x_b.'), p.F-48 (PDF p.66); zero-pair graph and its complete bipartite components, §F.6.6.2, p.F-48; contraction formula (F.26) and matching cosets (F.27), p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_25_color_class_bound {n : ℕ} (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ) (s₁ s₂ : ℂ) (h₁ : s₁ ∈ Φ)
    (h₂ : s₂ ∈ Φ) (h12 : s₁ ≠ s₂) (p q r b : Fin n) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hbp : b ≠ p) (hbq : b ≠ q)
    (hmatch : ∃ σ : Fin n → Fin n, ∀ s ∈ Φ, (∃ x : Fin n → Bool,
        f (Function.update (Function.update x p false) q false) -
          s * f (Function.update (Function.update x p true) q true) ≠ 0) →
      ∀ x : Fin n → Bool,
        (f (Function.update (Function.update x p false) q false) -
            s * f (Function.update (Function.update x p true) q true) ≠ 0 ↔
          ∀ a, a ≠ p → a ≠ q → x a = x (σ a)))
    (x₀ : Fin n → Bool) (hx₀ : f x₀ ≠ 0)
    (hZ : ∀ x, f x ≠ 0 → x p ≠ x b ∧ x q ≠ x b ∧ x r ≠ x b) : False := by sorry

end FullHolant.Supplement
