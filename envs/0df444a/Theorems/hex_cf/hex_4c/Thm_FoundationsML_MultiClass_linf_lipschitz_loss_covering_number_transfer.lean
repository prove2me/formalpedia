-- Prove2me | Theorems.hex_cf.hex_4c.Thm_FoundationsML_MultiClass_linf_lipschitz_loss_covering_number_transfer
-- name    : FoundationsML.MultiClass.linf_lipschitz_loss_covering_number_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:05.877506+00:00
-- url     : https://prove2.me/theorems/cf4c7b62-934c-50f2-bd52-f5927999bff2
-- title:
--   $\ell_\infty$-Lipschitz losses transfer covers: $\mathcal N_\infty(L\epsilon,\Psi\circ A)\le\mathcal N_\infty(\epsilon,A)$
-- statement:
--   This is Step 2 of the proof of Theorem 23 of Lei, Dogan, Zhou and Kloft: empirical $\ell_\infty$-covering numbers of a multi-class loss class are controlled by those of the class of score vectors, provided the losses are Lipschitz with respect to the $\ell_\infty$-norm. Together with Lemma 22 this turns bounds on the worst-case Rademacher complexity of the linear class into covering-number and Rademacher bounds for the loss class.
--
--   Let $n,c\ge0$, and for each example $i\in\{1,\dots,n\}$ let $\Psi_i:\mathbb R^c\to\mathbb R$ (in the paper $\Psi_i=\Psi_{y_i}$) be $L$-Lipschitz with respect to the $\ell_\infty$-norm:
--   $$
--   |\Psi_i(s)-\Psi_i(s')|\le L\,\|s-s'\|_\infty\qquad(s,s'\in\mathbb R^c).
--   $$
--   Let $A\subseteq\mathbb R^{n\times c}$ be a set of score matrices $a=(a_{i,k})$; in the paper, $a_{i,k}=\langle w_k,\varphi(x_i)\rangle$ for $\tau(w)\le\Lambda$. Let
--   $$
--   B=\{(\Psi_1(a_{1,\cdot}),\dots,\Psi_n(a_{n,\cdot})):\ a\in A\}\subseteq\mathbb R^n .
--   $$
--   For $\epsilon\ge0$, write $\mathcal N_\infty(\epsilon,A)$ for the least cardinality of a finite set $C\subseteq\mathbb R^{n\times c}$ such that every $a\in A$ has some $r\in C$ with $\max_{i,k}|a_{i,k}-r_{i,k}|\le\epsilon$, and define $\mathcal N_\infty(\epsilon,B)$ similarly in $\mathbb R^n$. If $A$ has a finite $\epsilon$-cover, then
--   $$
--   \mathcal N_\infty(L\epsilon,B)\ \le\ \mathcal N_\infty(\epsilon,A).
--   $$
--
--   **Formalization Note** The $\ell_\infty$-norm on $\mathbb R^c$ is the sup norm of `Fin c → ℝ`. Covering numbers are `sInf` of the set of cardinalities of covers. The finiteness hypothesis on $A$ ensures that $\mathcal N_\infty(\epsilon,A)$ is the genuine minimum; the paper's covering numbers are finite in this setting.
-- source:
--   Y. Lei, U. Dogan, D.-X. Zhou, M. Kloft, Data-dependent Generalization Bounds for Multi-class Classification, IEEE Trans. Inform. Theory 65(5) (2019); arXiv:1706.09814v2, https://arxiv.org/abs/1706.09814, Section 6.2, proof of Theorem 23, Step 2, eqs. (56)-(58), pp. 29-30

import Mathlib

namespace FoundationsML.MultiClass

open Finset
theorem linf_lipschitz_loss_covering_number_transfer {n c : ℕ} (Ψ : Fin n → (Fin c → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hΨ : ∀ i (s s' : Fin c → ℝ), |Ψ i s - Ψ i s'| ≤ L * ‖s - s'‖)
    (A : Set (Fin n → Fin c → ℝ)) (ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∃ C : Finset (Fin n → Fin c → ℝ), ∀ a ∈ A, ∃ r ∈ C, ∀ i k, |a i k - r i k| ≤ ε) :
    sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ b ∈ (fun a : Fin n → Fin c → ℝ => fun i => Ψ i (a i)) '' A, ∃ u ∈ C, ∀ i, |b i - u i| ≤ L * ε} ≤
      sInf {m | ∃ C : Finset (Fin n → Fin c → ℝ), C.card = m ∧
        ∀ a ∈ A, ∃ r ∈ C, ∀ i k, |a i k - r i k| ≤ ε} := by sorry

end FoundationsML.MultiClass
