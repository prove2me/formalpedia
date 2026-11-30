-- Prove2me | Theorems.hex_78.hex_8f.Thm_FullHolant_Supplement_theorem_F_6_27_step1_constant_coefficient
-- name    : FullHolant.Supplement.theorem_F_6_27_step1_constant_coefficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:05:43.710749+00:00
-- url     : https://prove2.me/theorems/788fa1df-dc66-5200-872a-102ae4aca7bc
-- title:
--   Theorem F.6.27, Step 1 — matching supports of phase contractions force a nonzero constant Walsh coefficient $a_\emptyset\neq0$
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ with $n\ge5$, and let $\Phi\subseteq\mathbb C\setminus\{0\}$ be a set of phases containing two distinct elements. For distinct variables $i,j$, a phase $s$ and a string $x$, write the phase contraction (Equation (F.26)) as
--   $$c^{s}_{ij}(x)=F(x_{i,j\leftarrow0})-s\,F(x_{i,j\leftarrow1}),$$
--   where $x_{i,j\leftarrow b}$ sets both coordinates $i,j$ to $b$. Assume:
--
--   1. **(Lemma F.6.25)** for every pair $i\ne j$, some phase contraction $c^{s}_{ij}$ with $s\in\Phi$ is not identically zero;
--   2. **(Lemma F.6.24)** for every pair $i\ne j$, there is a fixed-point-free map $\sigma$ on the residual variables $[n]\setminus\{i,j\}$ (the common matching) such that every nonzero contraction $c^{s}_{ij}$, $s\in\Phi$, has support exactly the matching coset
--   $$\{x : x_a=x_{\sigma(a)}\text{ for every }a\notin\{i,j\}\}.$$
--
--   Then the constant Walsh coefficient is nonzero:
--   $$a_\emptyset=F(\mathbf 0)\neq0.$$
--
--   This is Step 1 of the proof of Theorem F.6.27, which bounds the minimum nonbinary arity in the odd-cyclic case by four. It permits the normalization $a_\emptyset=1$ used in the later steps, where the weight-two coefficients $a_{pq}$ define the matching $W_f$.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$, and $a_S=F(\mathbf 1_S)$. Strings on the residual variables are represented by full strings $x\in\{0,1\}^n$ whose coordinates $i,j$ are overwritten. The matching hypothesis needs only that $\sigma$ has no fixed points among residual variables; the involution property is not used.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 1 ('the constant coefficient is nonzero. If a_∅ = 0, the all-zero coefficient (∂^{K+(s)}_{ij} f̃)(0) = −s a_ij of a nonzero matching contraction forces a_ij ≠ 0 for every pair. Hence all contractions are nonzero. For disjoint pairs ij, pq, (∂^{K+(s)}_{ij} f̃)(e_p+e_q) = a_pq − s a_ijpq is nonzero at some phase. The common matching from Lemma F.6.24 would therefore contain every edge on its at least four residual variables, impossible.'), p.F-49 (PDF p.67); contraction formula (F.26) and matching cosets (F.27), p.F-47 (PDF p.65); Lemmas F.6.24 and F.6.25, pp.F-47–F-48.

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_step1_constant_coefficient {n : ℕ} (hn : 5 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (hΦ0 : ∀ s ∈ Φ, s ≠ 0) (s₁ s₂ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₁₂ : s₁ ≠ s₂)
    (hnz : ∀ i j : Fin n, i ≠ j → ∃ s ∈ Φ, ∃ x : Fin n → Bool,
      f (Function.update (Function.update x i false) j false) -
        s * f (Function.update (Function.update x i true) j true) ≠ 0)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a))) :
    f (fun _ => false) ≠ 0 := by sorry

end FullHolant.Supplement
