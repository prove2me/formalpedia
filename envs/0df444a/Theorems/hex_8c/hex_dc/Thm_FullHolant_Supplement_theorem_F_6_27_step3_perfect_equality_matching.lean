-- Prove2me | Theorems.hex_8c.hex_dc.Thm_FullHolant_Supplement_theorem_F_6_27_step3_perfect_equality_matching
-- name    : FullHolant.Supplement.theorem_F_6_27_step3_perfect_equality_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:12:58.641208+00:00
-- url     : https://prove2.me/theorems/8cdcd589-37c3-54d0-85f5-ba259aeb646e
-- title:
--   Theorem F.6.27, Steps 2–3 — a nonempty $W_f$ is a perfect matching of global equality constraints
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$ with $n\ge6$, and let $\Phi\subseteq\mathbb C$ be a set of phases containing three distinct elements. For distinct variables $i,j$, a phase $s$ and a string $x$, write the phase contraction (Equation (F.26)) as
--   $$c^{s}_{ij}(x)=F(x_{i,j\leftarrow0})-s\,F(x_{i,j\leftarrow1}),$$
--   where $x_{i,j\leftarrow b}$ sets both coordinates $i,j$ to $b$. Write $a_S=F(\mathbf 1_S)$. Assume:
--
--   1. **(Lemma F.6.24)** for every pair $i\ne j$, there is a perfect matching $\sigma$ of the residual variables $[n]\setminus\{i,j\}$ (an involution without fixed points) such that every nonzero contraction $c^{s}_{ij}$, $s\in\Phi$, has support exactly the matching coset $\{x : x_a=x_{\sigma(a)}\text{ for every }a\notin\{i,j\}\}$;
--   2. **(Step 1)** $a_\emptyset\neq0$;
--   3. $W_f=\{\{p,q\} : a_{pq}\ne0\}$ is nonempty: $a_{uv}\ne0$ for some $u\ne v$.
--
--   Then:
--
--   1. $W_f$ is a matching: no $p$ has two distinct neighbours $q\ne r$ with $a_{pq}\ne0\ne a_{pr}$;
--   2. every edge of $W_f$ is a global equality constraint (Equation (F.30)):
--   $$a_{pq}\neq0\ \Longrightarrow\ \mathrm{supp}(F)\subseteq\{z : z_p=z_q\};$$
--   3. $W_f$ is perfect: every variable $w$ has a partner $t\neq w$ with $a_{wt}\ne0$.
--
--   Together these items make up Step 2 of the proof of Theorem F.6.27 ('a nonempty $W_f$ factors $f$'); the theorem name's 'step3' only numbers this formalization in a sequence (Step 1: constant coefficient; matching; perfectness). Step 3 of the paper, an empty $W_f$ is impossible, is the separate `theorem_F_6_27_empty_W_impossible`. Together they identify $\tilde f$ with a logical coefficient tensor $h(t_1,\dots,t_r)$, $r=n/2$, on the common bits of the edges $E_1,\dots,E_r$ of $W_f$. This is the form to which the rank-one restriction Lemma F.6.26 is then applied.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$. Strings on the residual variables are represented by full strings $x\in\{0,1\}^n$ whose coordinates $i,j$ are overwritten. The paper normalizes $a_\emptyset=1$; only $a_\emptyset\ne0$ is used. Items 1–2 hold already for $n\ge5$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('a nonempty W_f factors f ... so W_f is a matching. Moreover, every pq ∈ W_f is a global equality constraint ... (F.30). Fix E_1 = {u, v} ∈ W_f and R = [n] ∖ E_1. In a (u, k)-contraction, the all-zero string has the unique lift x_u = x_k = x_v = 0. Hence, for p, q ∈ R ∖ {k}, its coefficient at e_p + e_q is exactly a_pq. Its matching therefore consists of the W_f-edges on R ∖ {k} and one edge incident with v. Since that last edge cannot cover all n − 2 ≥ 4 variables, the induced matching on R is nonempty. Choose k on one of its edges, with partner ℓ. In the (u, k)-contraction, ℓ has no incident W_f-edge left, so it must be the partner of v. Any vertex unmatched in W_f|_R would also have to be matched to v, which is impossible. Thus W_f = {E_1, ..., E_r} is perfect'), pp.F-49–F-50 (PDF pp.67–68); contraction formula (F.26) and Lemma F.6.24, p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_step3_perfect_equality_matching {n : ℕ} (hn : 6 ≤ n) (f : (Fin n → Bool) → ℂ) (Φ : Set ℂ)
    (s₁ s₂ s₃ : ℂ) (h₁ : s₁ ∈ Φ) (h₂ : s₂ ∈ Φ) (h₃ : s₃ ∈ Φ)
    (h12 : s₁ ≠ s₂) (h23 : s₂ ≠ s₃) (h13 : s₁ ≠ s₃)
    (hmatch : ∀ i j : Fin n, i ≠ j → ∃ σ : Fin n → Fin n,
      (∀ a, a ≠ i → a ≠ j → σ a ≠ a ∧ σ a ≠ i ∧ σ a ≠ j ∧ σ (σ a) = a) ∧
      ∀ s ∈ Φ, (∃ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) ≠ 0) →
        ∀ x : Fin n → Bool,
          (f (Function.update (Function.update x i false) j false) -
              s * f (Function.update (Function.update x i true) j true) ≠ 0 ↔
            ∀ a, a ≠ i → a ≠ j → x a = x (σ a)))
    (hF0 : f (fun _ => false) ≠ 0) (u v : Fin n) (huv : u ≠ v)
    (hE : f (Function.update (Function.update (fun _ : Fin n => false) u true) v true) ≠ 0) :
    (∀ p q r : Fin n, p ≠ q → p ≠ r → q ≠ r →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0 →
      f (Function.update (Function.update (fun _ : Fin n => false) p true) r true) ≠ 0 → False) ∧
    (∀ p q : Fin n,
      f (Function.update (Function.update (fun _ : Fin n => false) p true) q true) ≠ 0 →
      ∀ z : Fin n → Bool, f z ≠ 0 → z p = z q) ∧
    (∀ w : Fin n, ∃ t : Fin n, t ≠ w ∧
      f (Function.update (Function.update (fun _ : Fin n => false) w true) t true) ≠ 0) := by sorry

end FullHolant.Supplement
