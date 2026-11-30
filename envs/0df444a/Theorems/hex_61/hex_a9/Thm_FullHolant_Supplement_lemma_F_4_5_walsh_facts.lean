-- Prove2me | Theorems.hex_61.hex_a9.Thm_FullHolant_Supplement_lemma_F_4_5_walsh_facts
-- name    : FullHolant.Supplement.lemma_F_4_5_walsh_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:09:44.704138+00:00
-- url     : https://prove2.me/theorems/61a9b5b5-e05b-45df-82dc-440fb961dd01
-- title:
--   §F.4.5 — Walsh parity gives complement (anti)invariance; $P^{\mathsf T}XP=2Z$ and $P^{-1}(BX)P=2\tilde BZ$
-- statement:
--   Let $P = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$, $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and $Z = \mathrm{diag}(1,-1)$. For an arity-$r$ Walsh array $\tilde f : \mathbb F_2^r \to \mathbb C$, let
--   $$f(x) = \sum_{y \in \mathbb F_2^r} (-1)^{x \cdot y}\, \tilde f(y)$$
--   be its inverse Walsh transform $f = P^{\otimes r} \tilde f$, as in (F.10). Write $\bar x$ for the bitwise complement and $\mathrm{wt}(y)$ for the Hamming weight.
--
--   1. If $\tilde f$ has even-parity support ($\tilde f(y) \neq 0 \Rightarrow \mathrm{wt}(y)$ even), then $f$ is complement-invariant: $f(\bar x) = f(x)$ for all $x$.
--   2. If $\tilde f$ has odd-parity support, then $f(\bar x) = -f(x)$ for all $x$.
--   3. $P^{\mathsf T} X P = 2Z$.
--   4. For every ordered binary $B$, with $\tilde B = P^{-1} B (P^{-1})^{\mathsf T}$ and $P^{-1} = \tfrac12 P$,
--   $$P^{-1}(BX)P = 2\,\tilde B Z .$$
--
--   Items 1–2 relate the parity of Walsh supports to complement symmetry, which is used throughout the height-one analysis. Items 3–4 show that in Walsh coordinates an $X$-edge becomes the kernel $2Z$ and that the Walsh transfer class of a nonsingular binary is $[\tilde B Z]$.
--
--   **Formalization Note.** Strings are `Fin r → Bool`, and $x \cdot y$ is the number of coordinates where both bits are $1$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.4.5, Equation (F.10) and the following text ('f(x) = Σ_y (−1)^{x·y} f̃(y). Consequently, if f̃ has even-parity support then f is complement-invariant, meaning f(x̄) = f(x). If f̃ has odd-parity support, then f(x̄) = −f(x) ... P^{-1} T_B P = P^{-1}(BX)P = 2 B̃ Z, B̃ = P^{-1} B (P^{-1})^T, since P^T X P = 2Z'), p.F-23 (PDF pp.41–42).

import Mathlib

namespace FullHolant.Supplement

theorem lemma_F_4_5_walsh_facts {r : ℕ} (ft : (Fin r → Bool) → ℂ) :
    let f : (Fin r → Bool) → ℂ := fun x =>
      ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card * ft y
    let wt : (Fin r → Bool) → ℕ := fun y => (Finset.univ.filter (fun i => y i)).card
    ((∀ y, ft y ≠ 0 → Even (wt y)) → ∀ x, f (fun i => !x i) = f x) ∧
    ((∀ y, ft y ≠ 0 → Odd (wt y)) → ∀ x, f (fun i => !x i) = - f x) ∧
    (!![(1 : ℂ), 1; 1, -1].transpose * !![0, 1; 1, 0] * !![(1 : ℂ), 1; 1, -1]
        = (2 : ℂ) • !![(1 : ℂ), 0; 0, -1]) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      ((1 / 2 : ℂ) • !![(1 : ℂ), 1; 1, -1]) * (B * !![0, 1; 1, 0]) * !![(1 : ℂ), 1; 1, -1] =
        (2 : ℂ) • ((((1 / 2 : ℂ) • !![(1 : ℂ), 1; 1, -1]) * B *
          ((1 / 2 : ℂ) • !![(1 : ℂ), 1; 1, -1]).transpose) * !![(1 : ℂ), 0; 0, -1])) := by sorry

end FullHolant.Supplement
