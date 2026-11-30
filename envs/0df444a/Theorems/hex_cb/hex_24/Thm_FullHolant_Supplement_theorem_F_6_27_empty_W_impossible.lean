-- Prove2me | Theorems.hex_cb.hex_24.Thm_FullHolant_Supplement_theorem_F_6_27_empty_W_impossible
-- name    : FullHolant.Supplement.theorem_F_6_27_empty_W_impossible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:15:14.456129+00:00
-- url     : https://prove2.me/theorems/cb249559-f1dd-4a75-9bda-0108d7adaeeb
-- title:
--   Theorem F.6.27, Step 3 — an empty weight-two graph $W_f$ is impossible
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ with $n\ge6$, and let $\Phi\subseteq\mathbb C$ be a set of phases containing three distinct elements. For distinct variables $i,j$, a phase $s$ and a string $x$, write the phase contraction (Equation (F.26)) as
--   $$c^{s}_{ij}(x)=F(x_{i,j\leftarrow0})-s\,F(x_{i,j\leftarrow1}),$$
--   where $x_{i,j\leftarrow b}$ sets both coordinates $i,j$ to $b$. Write $a_S=F(\mathbf 1_S)$. Assume:
--
--   1. $a_\emptyset\ne0$ (Step 1), and $W_f$ is empty: $a_{pq}=0$ for all $p\ne q$;
--   2. **(Lemma F.6.24 and condition (C))** for every pair $i\ne j$, there is a perfect matching $\sigma$ of the residual variables $[n]\setminus\{i,j\}$ such that
--      - every nonzero contraction $c^{s}_{ij}$, $s\in\Phi$, has support exactly the matching coset $\{x : x_a=x_{\sigma(a)}\text{ for every }a\notin\{i,j\}\}$, and
--      - for every $s\in\Phi$ and any two distinct matching edges $e=\{p,\sigma p\}$, $e'=\{q,\sigma q\}$, the contraction satisfies the two-bit rank-one identity
--   $$c^s_{ij}(\mathbf 0)\,c^s_{ij}(\mathbf 1_{e\cup e'})=c^s_{ij}(\mathbf 1_{e})\,c^s_{ij}(\mathbf 1_{e'}).$$
--
--   Then these hypotheses are contradictory.
--
--   This is Step 3 of the proof of Theorem F.6.27. With $W_f=\emptyset$, the identity becomes
--   $$a_\emptyset\bigl(a_{e\cup e'}-s\,a_{\{i,j\}\cup e\cup e'}\bigr)=s^2\,a_{\{i,j\}\cup e}\,a_{\{i,j\}\cup e'},$$
--   a quadratic in $s$ with nonzero leading coefficient. Together with Steps 1 and 2, this shows that the minimum nonbinary arity in the odd-cyclic case is four.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$. Strings on the residual variables are represented by full strings $x\in\{0,1\}^n$ whose coordinates $i,j$ are overwritten. The rank-one identity is the vanishing of the $2\times2$ minor of the contraction on the two edge bits, as holds for a product of binaries on the matching. The paper normalizes $a_\emptyset=1$; only $a_\emptyset\ne0$ is used. Three distinct phases suffice, as $\mu_N$ with $N\ge3$ provides.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 3 ('an empty W_f is impossible. Fix i, j. Every contraction now has constant coefficient one and is nonzero. Choose two edges e, e′ of its common residual matching. Full matching support gives a_{{i,j}∪e} a_{{i,j}∪e′} ≠ 0, while its two-bit rank-one identity is a_{e∪e′} − s a_{{i,j}∪e∪e′} = s² a_{{i,j}∪e} a_{{i,j}∪e′} (s ∈ µ_N). This nonzero quadratic cannot vanish at the N ≥ 3 distinct phases. The contradiction completes the proof.'), p.F-50 (PDF p.68); contraction formula (F.26) and matching cosets (F.27), p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_empty_W_impossible {n : ℕ} (hn : 6 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hF0 : f (fun _ => false) ≠ 0)
    (hW0 : ∀ p q : Fin n, p ≠ q →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) = 0)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a ∧ σ a ≠ i ∧ σ a ≠ j ∧ σ (σ a) = a) ∧
      (∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a))) ∧
      (∀ s ∈ Φ, ∀ p q : Fin n, p ≠ i → p ≠ j → q ≠ i → q ≠ j → q ≠ p → q ≠ σ p →
        let c : (Fin n → Bool) → ℂ := fun x =>
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true)
        let ep := Function.update (Function.update (fun _ : Fin n => false) p true) (σ p) true
        let eq := Function.update (Function.update (fun _ : Fin n => false) q true) (σ q) true
        c (fun _ => false) * c (Function.update (Function.update ep q true) (σ q) true) =
          c ep * c eq)) :
    False := by sorry

end FullHolant.Supplement
