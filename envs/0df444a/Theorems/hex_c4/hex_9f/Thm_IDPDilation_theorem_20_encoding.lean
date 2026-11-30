-- Prove2me | Theorems.hex_c4.hex_9f.Thm_IDPDilation_theorem_20_encoding
-- name    : IDPDilation.theorem_20_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:52:36.810574+00:00
-- url     : https://prove2.me/theorems/c49fd54a-23f1-59a1-8622-0770ca4cf230
-- title:
--   Theorem 20 of [Lig26]: the single-global-variable 4-block IP as a Lemma 18 instance, with $\|A\|_\infty\le tn\Delta$ and at most $n(r+s)t$ nonzero entries
-- statement:
--   Let $a\in\mathbb Z^r$, $c_i\in\mathbb Z^s$, $B_i\in\{-\Delta,\dots,\Delta\}^{r\times t}$ and $D_i\in\{-\Delta,\dots,\Delta\}^{s\times t}$ for $i\in[n]$, and let $b_0\in\mathbb Z^r$, $b_i\in\mathbb Z^s$. Form
--
--   $$C=\begin{pmatrix}a\\c_1\\\vdots\\c_n\end{pmatrix},\qquad A=\begin{pmatrix}B_1&\cdots&B_n\\D_1&&\\&\ddots&\\&&D_n\end{pmatrix},\qquad b=\begin{pmatrix}b_0\\b_1\\\vdots\\b_n\end{pmatrix},$$
--
--   with $d=r+sn$ rows. Then:
--
--   1. for every $x_0\in\mathbb Z$ and $x=(x_1,\dots,x_n)\in(\mathbb Z^t)^n$, the constraints of the 4-block IP of Theorem 20,
--   $$a x_0+B_1x_1+\dots+B_nx_n=b_0,\qquad c_ix_0+D_ix_i=b_i\ (i\in[n]),$$
--   hold if and only if $Cx_0+Ax=b$;
--   2. $\|A\|_\infty=\max_{\text{rows}}\sum_{\text{cols}}|A_{\cdot\cdot}|\le tn\Delta$;
--   3. $A$ has at most $n(r+s)t$ nonzero entries, so a product $Ax$ costs $O(n(r+s)t)$ operations.
--
--   These are the three facts the proof of Theorem 20 of [Lig26] uses to instantiate the framework of Lemma 18 with $U=tn\Delta$ and $T_{\mathrm{mul}}=O(n(r+s)t)$.
--
--   **Formalization Note** Rows of $A$ are indexed by `Fin r ⊕ (Fin n × Fin s)` and columns by `Fin n × Fin t`; $A$, $C$ and $b$ are specified entrywise.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 37, proof of Theorem 20: 'We directly apply Lemma 18 to the matrices C = [a; c1; ...; cn], A = [B1 ... Bn; D1 ...; Dn], d = r + sn, right-hand side vector b = [b0; b1; ...; bn] ... we can estimate ||A||_inf <= tn∆ =: U, compute a product Ax in time Tmul = O(n(r+s)t)'.

import Mathlib

namespace IDPDilation

theorem theorem_20_encoding {n r s t : ℕ} (Δ : ℕ) (a : Fin r → ℤ) (c : Fin n → Fin s → ℤ)
    (B : Fin n → Matrix (Fin r) (Fin t) ℤ) (D : Fin n → Matrix (Fin s) (Fin t) ℤ)
    (hB : ∀ i p k, |B i p k| ≤ Δ) (hD : ∀ i q k, |D i q k| ≤ Δ)
    (b0 : Fin r → ℤ) (b : Fin n → Fin s → ℤ)
    (A : Matrix (Fin r ⊕ (Fin n × Fin s)) (Fin n × Fin t) ℤ)
    (hA1 : ∀ p i k, A (Sum.inl p) (i, k) = B i p k)
    (hA2 : ∀ i q i' k, A (Sum.inr (i, q)) (i', k) = if i = i' then D i q k else 0)
    (C : Fin r ⊕ (Fin n × Fin s) → ℤ)
    (hC1 : ∀ p, C (Sum.inl p) = a p) (hC2 : ∀ i q, C (Sum.inr (i, q)) = c i q)
    (bb : Fin r ⊕ (Fin n × Fin s) → ℤ)
    (hb1 : ∀ p, bb (Sum.inl p) = b0 p) (hb2 : ∀ i q, bb (Sum.inr (i, q)) = b i q) :
    (∀ (x0 : ℤ) (x : Fin n → Fin t → ℤ),
      ((∀ p, a p * x0 + ∑ i, ∑ k, B i p k * x i k = b0 p) ∧
        (∀ i q, c i q * x0 + ∑ k, D i q k * x i k = b i q)) ↔
      (∀ row, C row * x0 + A.mulVec (fun ik => x ik.1 ik.2) row = bb row)) ∧
    (∀ row, ∑ col, |A row col| ≤ (t * n * Δ : ℕ)) ∧
    ((Finset.univ.filter (fun e : (Fin r ⊕ (Fin n × Fin s)) × (Fin n × Fin t) =>
        A e.1 e.2 ≠ 0)).card ≤ n * (r + s) * t) := by sorry

end IDPDilation
