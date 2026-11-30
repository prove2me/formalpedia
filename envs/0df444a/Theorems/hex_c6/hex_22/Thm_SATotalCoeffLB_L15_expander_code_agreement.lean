-- Prove2me | Theorems.hex_c6.hex_22.Thm_SATotalCoeffLB_L15_expander_code_agreement
-- name    : SATotalCoeffLB.L15.expander_code_agreement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:58.478704+00:00
-- url     : https://prove2.me/theorems/c622f391-b0ef-5121-9d6c-4fe2d19151f0
-- title:
--   Lossless expander codes have linear distance and their tensor square is agreement testable
-- statement:
--   Let $0<\delta\le1$ and $r\in\mathbb N$, and let $\mathrm{nbr}:[6r]\times[13]\to[r]$ define a bipartite multigraph in which every right vertex has at most $78$ incident edges and every set $S\subseteq[6r]$ with $|S|\le 6\delta r$ has at least $11|S|$ distinct neighbours. Let $h\in\mathbb F_2^{r\times 6r}$ be its parity-check matrix, $h_{k,i}=\#\{\ell:\mathrm{nbr}(i,\ell)=k\}\bmod 2$, and $C=\ker h\subseteq\mathbb F_2^{n}$, $n=6r$. Then:
--
--   1. every nonzero $z\in C$ has Hamming weight at least $\delta n$;
--   2. $C\otimes C$ is $\kappa_0$-agreement testable with $\kappa_0=\delta^2/5000$: for all $w_1,w_2\in\mathbb F_2^{n\times n}$ whose rows (for $w_1$), respectively columns (for $w_2$), lie in $C$, there is $w\in C\otimes C$ with
--   $$\kappa_0\, n\,\big(\#\{a: w_1(a,\cdot)\ne w(a,\cdot)\}+\#\{b: w_2(\cdot,b)\ne w(\cdot,b)\}\big)\ \le\ \#\{(a,b): w_1(a,b)\ne w_2(a,b)\}.$$
--
--   This is the base-code ingredient of the left-right Cayley complex construction of locally testable codes: expander codes are smooth, and the tensor product of a smooth code with any code of linear distance is robustly (equivalently, agreement) testable.
-- source:
--   Dinur–Sudan–Wigderson, Robust local testability of tensor products of LDPC codes (DSW06), Proposition 2, Lemma 1 (Props. 4–6) and Lemma 2; agreement testability as in Dinur–Evra–Livne–Lubotzky–Mozes, Locally testable codes with constant rate, distance, and locality, arXiv:2111.04808, Definition 2.8 and Lemma 2.9.

import Mathlib

namespace SATotalCoeffLB.L15

theorem expander_code_agreement (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (r : ℕ)
    (nbr : Fin (6 * r) → Fin 13 → Fin r)
    (hdeg : ∀ j : Fin r,
      (Finset.univ.filter fun p : Fin (6 * r) × Fin 13 => nbr p.1 p.2 = j).card ≤ 78)
    (hexp : ∀ S : Finset (Fin (6 * r)), (S.card : ℝ) ≤ δ * (6 * r : ℕ) →
      11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) :
    (∀ z : Fin (6 * r) → ZMod 2,
        (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec z = 0 →
        z ≠ 0 → δ * (6 * r : ℕ) ≤ ((Finset.univ.filter fun i => z i ≠ 0).card : ℝ)) ∧
    ∀ w₁ w₂ : Fin (6 * r) → Fin (6 * r) → ZMod 2,
      (∀ a, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec (w₁ a) = 0) →
      (∀ b, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec
            (fun a => w₂ a b) = 0) →
      ∃ w : Fin (6 * r) → Fin (6 * r) → ZMod 2,
        (∀ a, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec (w a) = 0) ∧
        (∀ b, (Matrix.of fun (k : Fin r) (i : Fin (6 * r)) =>
          (((Finset.univ.filter fun l : Fin 13 => nbr i l = k).card : ℕ) : ZMod 2)).mulVec
            (fun a => w a b) = 0) ∧
        δ ^ 2 / 5000 * (6 * r : ℕ) *
            (((Finset.univ.filter fun a => w₁ a ≠ w a).card : ℝ) +
              ((Finset.univ.filter fun b => (fun a => w₂ a b) ≠ (fun a => w a b)).card : ℝ)) ≤
          ((Finset.univ.filter fun p : Fin (6 * r) × Fin (6 * r) =>
            w₁ p.1 p.2 ≠ w₂ p.1 p.2).card : ℝ) := by sorry

end SATotalCoeffLB.L15
