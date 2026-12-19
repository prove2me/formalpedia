-- Prove2me | Theorems.hex_da.hex_b9.Thm_TalComposition_kalai_question_negative
-- name    : TalComposition.kalai_question_negative
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-19T08:56:59.663278+00:00
-- url     : https://prove2.me/theorems/dab94ab2-da52-54b6-a7a4-d9bc4fd791bb
-- title:
--   Kalai's question (Mossel-O'Donnell-Servedio) has a negative answer
-- statement:
--   A. Kalai asked (Mossel-O'Donnell-Servedio) whether a parity restriction must exist in the following situation. Let $g:\{0,1\}^n\to\{0,1\}$ have real degree at most $n/3$. Is there then a restriction fixing at most $2n/3$ of the variables under which $g$ becomes a parity function? A positive answer would give a roughly $N^{2k/3}$ algorithm for learning $k$-juntas. The answer is **no**: the universal statement is false. This is Tal's ITCS 2013 counterexample (Theorem 1 with $\varepsilon=\delta<1/3$). Degree at most $n/3$ is stated as: every Fourier coefficient with $3|S|>n$ vanishes. A restriction fixing at most $2n/3$ variables is a set $F$ with $3|F|\le 2n$.
--
--   **Conventions.** Booleans are encoded as $\mathrm{true}\mapsto-1$, $\mathrm{false}\mapsto+1$. "Degree at most $d$ over the reals" is stated as: every unnormalised Fourier coefficient $\sum_x\chi_S(x)(-1)^{f(x)}$ with $|S|>d$ vanishes, where $\chi_S(x)=\prod_{i\in S}(-1)^{x_i}$. For $|S|\ge1$ this is the same as the vanishing of the coefficients of $f$ as a $\{0,1\}$-valued polynomial, so it is the real degree. "$f$ becomes a parity function under the restriction $x|_F=a|_F$" is stated as: there exist $w$ and $c$ with $f(x)=c\oplus\bigoplus_{i\in w}x_i$ for every $x$ agreeing with $a$ on $F$. Constants count as parities ($w=\emptyset$), as in Definition 2.4 of the source. "Infinitely many $N$" is stated as: for every $N_0$ there is such an $N\ge N_0$.
-- source:
--   A. Tal, "Properties and Applications of Boolean Function Composition", Proceedings of the 4th Innovations in Theoretical Computer Science Conference (ITCS 2013), pp. 441-454 (preprint ECCC TR12-163 / arXiv:1211.4473). Question 1.1 (A. Kalai's question from Mossel-O'Donnell-Servedio, "Learning functions of k relevant variables", JCSS 2004), Definition 2.4 (minimal restriction size mr: f is a parity function / affine over F2 if f(x) = c + sum_{i in S} x_i mod 2), Example 4.1 (WHIP_n), Theorem 4.2, Lemma 3.1 (Properties 1 and 8), and Theorem 1 (restated in Section 4.2): "For any eps > 0 and delta > 0 there exist infinitely many integers N and Boolean functions f : {0,1}^N -> {0,1} such that deg(f) <= eps*N and mr(f) >= (1-delta)*N. In particular, for eps = delta < 1/3 this answers A. Kalai's question."

import Mathlib

theorem TalComposition.kalai_question_negative :
    ¬ ∀ (n : ℕ) (g : (Fin n → Bool) → Bool),
      (∀ S : Finset (Fin n), n < 3 * S.card →
        ∑ x : Fin n → Bool, (∏ i ∈ S, if x i then (-1 : ℤ) else 1) * (if g x then -1 else 1) = 0) →
      ∃ (F : Finset (Fin n)) (a : Fin n → Bool), 3 * F.card ≤ 2 * n ∧
        ∃ (w : Finset (Fin n)) (c : Bool), ∀ x : Fin n → Bool, (∀ i ∈ F, x i = a i) →
          g x = xor c (decide (Odd (w.filter (fun i => x i = true)).card)) := by sorry
