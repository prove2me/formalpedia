-- Prove2me | Theorems.hex_6d.hex_4b.Thm_FoundationsML_MultiClass_decision_tree_permissible_dominates_error
-- name    : FoundationsML.MultiClass.decision_tree_permissible_dominates_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:30.789053+00:00
-- url     : https://prove2.me/theorems/6d4be5a7-2402-5a5c-bf12-27663d38d5ac
-- title:
--   Permissible splitting criteria dominate the error: $G(q)\ge2\min(q,1-q)$ (Kearns–Mansour, Section 2)
-- statement:
--   This is the domination property of permissible splitting criteria stated in Section 2 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 2. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** A function $G:[0,1]\to\mathbb R$ is a *permissible splitting criterion* if:
--
--   1. $G$ is symmetric about $1/2$: $G(x)=G(1-x)$ for all $x\in[0,1]$;
--   2. $G(1/2)=1$ and $G(0)=G(1)=0$;
--   3. $G$ is concave on $[0,1]$.
--
--   For a decision tree $T$ with leaves $\ell$ of weight $w(\ell)\ge0$ and positive fraction $q(\ell)\in[0,1]$, the error and the potential are
--   $$\epsilon(T)=\sum_\ell w(\ell)\min\{q(\ell),1-q(\ell)\},\qquad G(T)=\sum_\ell w(\ell)\,G(q(\ell)).$$
--
--   **Statement.** If $G$ is permissible, then
--   $$G(q)\ge2\min\{q,1-q\}\qquad\text{for all }q\in[0,1],$$
--   and consequently $\epsilon(T)\le G(T)$ for every tree $T$.
--
--   The source states the weaker form $G(q)\ge\min\{q,1-q\}$. This inequality is what makes the potential $G_t$ an upper bound on the training error $\epsilon_t$, so driving $G_t$ below $\epsilon$ drives the error below $\epsilon$. Theorems 8–10 of the source all conclude this way.
--
--   **Formalization Note.** A tree is represented only through its finitely many leaves, indexed by `Fin n`, with weights $w$ and fractions $q$.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 2, Section 2, definition of permissible splitting criterion and the remark G(q) >= min(q,1-q), G(T) >= eps(T). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_permissible_dominates_error (G : ℝ → ℝ) (hsym : ∀ x ∈ Set.Icc (0:ℝ) 1, G x = G (1 - x))
    (h12 : G (1 / 2) = 1) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) G) :
    (∀ q ∈ Set.Icc (0:ℝ) 1, 2 * min q (1 - q) ≤ G q) ∧
    (∀ (n : ℕ) (w q : Fin n → ℝ), (∀ l, 0 ≤ w l) → (∀ l, q l ∈ Set.Icc (0:ℝ) 1) →
      ∑ l, w l * min (q l) (1 - q l) ≤ ∑ l, w l * G (q l)) := by sorry

end FoundationsML.MultiClass
