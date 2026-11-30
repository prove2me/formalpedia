-- Prove2me | Theorems.hex_ca.hex_6f.Thm_FullHolant_Supplement_lemma_F_5_2_join_endpoints
-- name    : FullHolant.Supplement.lemma_F_5_2_join_endpoints
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:22:25.678782+00:00
-- url     : https://prove2.me/theorems/ca6f5da4-ed11-549c-b1fa-2df8bca5a59c
-- title:
--   Lemma F.5.2 (proof) — endpoint values of the X-joined gadget from the self-loop outputs P and N
-- statement:
--   Let $d\ge0$ and let $P,N$ be arity-$2d$ signatures, written as functions $P(a,y)$, $N(a,y)$ of two blocks $a,y\in\{0,1\}^d$. Write $\mathrm{wt}$ for Hamming weight and $\bar y$ for the bitwise complement. Assume that both signatures are supported on total weights $\{0,d,2d\}$:
--   $$P(a,y)\ne0\ \text{or}\ N(a,y)\ne0\ \Longrightarrow\ \mathrm{wt}(a)+\mathrm{wt}(y)\in\{0,d,2d\}.$$
--   Assume also that $P(0^{2d})=0$ and $N(1^{2d})=0$. Join the last $d$ variables of $P$ to the last $d$ variables of $N$, in order, by $X$ edges. The result is
--   $$Q(a,b)=\sum_{y\in\{0,1\}^d}P(a,y)\,N(b,\bar y).$$
--   Then each endpoint sum has a single nonzero term:
--   1. $Q(0^d,0^d)=P(0^d,1^d)\,N(0^d,0^d)$;
--   2. $Q(1^d,1^d)=P(1^d,1^d)\,N(1^d,0^d)$.
--
--   3. (One-sided case.) If $N=n\,\delta_{0^{2d}}$, join both $d$-blocks of $N$ by $X$ edges to the last $d$ variables of two copies of $P$. For every $a,a'$ the result is
--   $$\sum_{y,y'}P(a,y)\,P(a',y')\,N(\bar y,\bar y')=n\,P(a,1^d)\,P(a',1^d).$$
--   In particular its endpoint values are $nP(0^d,1^d)^2$ and $nP(1^{2d})^2$.
--
--   In the proof of Lemma F.5.2 these identities show that the joined gadget is a mountain of height $d$. Its two endpoint values are products of central and endpoint values of the self-loop outputs $P,N$, and these are nonzero.
--
--   **Formalization Note.** Weight is the cardinality of the set of coordinates equal to `true`, and the $X$ edge pairs a bit with its negation. Part 3 needs no support hypothesis, so $N=n\delta_{0^{2d}}$ is written directly as an indicator.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.5.2 ('Expose the first d variables of each signature and join their last d variables in the same order by X edges ... Q(0^{2d}) = P(0^d,1^d)N(0^{2d}), Q(1^{2d}) = P(1^{2d})N(1^d,0^d)', and the one-sided case 'with values nP(0^d,1^d)^2 and nP(1^{2d})^2'), pp. F-26–F-27 (PDF pp. 44–45).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_5_2_join_endpoints (d : ℕ) (P N : (Fin d → Bool) → (Fin d → Bool) → ℂ)
    (hP : ∀ a y, P a y ≠ 0 →
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 0 ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = d ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 2 * d)
    (hN : ∀ a y, N a y ≠ 0 →
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 0 ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = d ∨
      (univ.filter (fun i => a i = true)).card + (univ.filter (fun i => y i = true)).card = 2 * d)
    (hP0 : P (fun _ => false) (fun _ => false) = 0)
    (hN1 : N (fun _ => true) (fun _ => true) = 0) :
    (∑ y, P (fun _ => false) y * N (fun _ => false) (fun i => !y i)) =
        P (fun _ => false) (fun _ => true) * N (fun _ => false) (fun _ => false) ∧
    (∑ y, P (fun _ => true) y * N (fun _ => true) (fun i => !y i)) =
        P (fun _ => true) (fun _ => true) * N (fun _ => true) (fun _ => false) ∧
    (∀ (n : ℂ) (a a' : Fin d → Bool),
      (∑ y, ∑ y', P a y * P a' y' *
          (if (fun i => !y i) = (fun _ => false) ∧ (fun i => !y' i) = (fun _ => false)
            then n else 0)) =
        n * P a (fun _ => true) * P a' (fun _ => true)) := by sorry

end FullHolant.Supplement
