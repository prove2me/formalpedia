-- Prove2me | Theorems.hex_ac.hex_55.Thm_SmoothVDCP_lemma_4_7
-- name    : SmoothVDCP.lemma_4_7
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:46:43.672062+00:00
-- url     : https://prove2.me/theorems/ac558b02-0921-5caf-bb01-ab20501faad8
-- title:
--   Lemma 4.7 — uniformity of the $A$-valued part of a combined label
-- statement:
--   Let $p$ be a prime, $L$ a finite abelian group and $A\le L$ a subgroup. Fix canonical coset representatives $[\cdot]_A:L\to L$: $a-[a]_A\in A$, $[a]_A=[b]_A$ whenever $a-b\in A$, and $[0]_A=0$.
--
--   Fix representative-valued functions $R_1,\dots,R_\ell:\mathbb F_p\to L$ (so $[R_i(x)]_A=R_i(x)$) with $R_i(0)=0$, a nonzero $\mathbf u\in\mathbb F_p^\ell$ and $\mathbf z\in\mathbb F_p^\ell$. Let $e_1,\dots,e_\ell:\mathbb F_p\to A$ be independent uniformly random functions vanishing at $0$, put $f_i=R_i+e_i$, and let $g(t)=\sum_i\bigl(f_i(z_i+tu_i)-f_i(z_i)\bigr)$. Then:
--   1. $[g]_A$ does not depend on $e_1,\dots,e_\ell$;
--   2. $g-[g]_A$ is a uniformly random $A$-valued function vanishing at $0$.
--
--   Fixing the $R_i=[f_i]_A$ (which determine $\mathbf u$) and $\mathbf z$ is the conditioning in the source. Since $[g]_A$ is then fixed by item 1, item 2 also holds conditioned on $[g]_A$.
--
--   **Formalization Note** As in Lemma 4.6, the label group $\widehat H$ is generalized to an arbitrary finite abelian group $L$, which is equivalent. Item 2 is an equality of distributions on functions $\mathbb F_p\to L$: the law of $g-[g]_A$ equals the law of a uniformly random $A$-valued function vanishing at $0$.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.2, Lemma 4.7

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

/-- **Lemma 4.7**, arXiv:2611.18857v1, §4.2. Let `L` be a finite abelian group (the label group
`Ĥ`), `A ≤ L`, and `rep : L → L` a choice of coset representatives (`a - rep a ∈ A`, `rep`
constant on cosets of `A`, `rep 0 = 0`). Fix representative-valued functions `R_i : 𝔽_p → L`
vanishing at `0`, a nonzero `u` and `z`. If `f_i = R_i + e_i` where `e_1, …, e_ℓ : 𝔽_p → A` are
independent uniformly random functions vanishing at `0`, then `[g]_A = rep ∘ g` does not depend
on the `e_i`, and `g - [g]_A` is a uniformly random `A`-valued function vanishing at `0`. -/
theorem lemma_4_7 (p : ℕ) [Fact p.Prime] (L : Type*) [AddCommGroup L] [Fintype L] [DecidableEq L]
    (A : AddSubgroup L) [DecidablePred (· ∈ A)]
    (rep : L → L) (hrep_mem : ∀ a, a - rep a ∈ A) (hrep_eq : ∀ a b, a - b ∈ A → rep a = rep b)
    (hrep_zero : rep 0 = 0)
    (ℓ : ℕ) (R : Fin ℓ → ZMod p → L) (hR : ∀ i x, rep (R i x) = R i x) (hR0 : ∀ i, R i 0 = 0)
    (u : Fin ℓ → ZMod p) (hu : u ≠ 0) (z : Fin ℓ → ZMod p) :
    let g : (Fin ℓ → Vanishing p A) → ZMod p → L := fun e =>
      (combine (fun i x => R i x + ((e i).1 x : L)) u z).1
    (∀ e e' : Fin ℓ → Vanishing p A, (fun t => rep (g e t)) = (fun t => rep (g e' t))) ∧
      PMF.map (fun e => fun t => g e t - rep (g e t))
          (PMF.uniformOfFintype (Fin ℓ → Vanishing p A)) =
        PMF.map (fun h : Vanishing p A => fun t => (h.1 t : L))
          (PMF.uniformOfFintype (Vanishing p A)) := by sorry

end SmoothVDCP
