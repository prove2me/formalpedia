-- Prove2me | Theorems.hex_4d.hex_61.Thm_SmoothVDCP_lemma_3_6
-- name    : SmoothVDCP.lemma_3_6
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:45:21.276605+00:00
-- url     : https://prove2.me/theorems/4d6122cd-9700-5e1c-9f51-263f6fdbe02f
-- title:
--   Lemma 3.6 — binomial coefficients of $t\mapsto g(z+tu)-g(z)$
-- statement:
--   Let $p$ be a prime, $n\in\mathbb N$ and $1\le d<p$, and let $\mathbf a^{(1)},\dots,\mathbf a^{(d)}\in\mathbb Z_p^n$. Put
--   $$g(x)=\sum_{j=1}^{d}\binom{x}{j}\mathbf a^{(j)}\qquad(x\in\mathbb Z_p).$$
--   Fix $z,u\in\mathbb Z_p$, and let $\mathbf c^{(j)}$ be the binomial-basis (finite-difference) coefficients of $h(t)=g(z+tu)-g(z)$. Then:
--   1. $h$ has degree at most $d$: $h(t)=\sum_{j=1}^{d}\binom{t}{j}\mathbf c^{(j)}$ for all $t\in\mathbb Z_p$;
--   2. its degree-$d$ coefficient is $\mathbf c^{(d)}=u^d\,\mathbf a^{(d)}$;
--   3. its linear coefficient is $\mathbf c^{(1)}=u\,\mathbf a^{(1)}+\mathbf r$, where $\mathbf r$ depends only on $\mathbf a^{(2)},\dots,\mathbf a^{(d)}$ (for the fixed $z,u$).
--
--   This is the computation behind the degree-reduction step: combining samples along a line multiplies the top coefficient by $u^d$.
--
--   **Formalization Note** "Determined by $\mathbf a^{(2)},\dots,\mathbf a^{(d)},z,u$" is stated as: changing $\mathbf a^{(1)}$ (and coefficients of index $>d$, which do not occur) leaves $\mathbf c^{(1)}-u\,\mathbf a^{(1)}$ unchanged. The hypothesis $d\ge1$ is implicit in the source (the sum starts at $j=1$ and the lemma speaks of a linear coefficient).
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §3.2, Lemma 3.6

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

/-- **Lemma 3.6**, arXiv:2611.18857v1, §3.2. Let `p` be prime, `1 ≤ d < p`, and
`g(x) = ∑_{j=1}^{d} \binom{x}{j} a^{(j)}` over `ℤ_p^n`. For all `z, u ∈ ℤ_p`, the map
`t ↦ g(z + t u) - g(z)` has degree at most `d` in the binomial basis (its coefficients are the
finite-difference coefficients `c_j`), its degree-`d` coefficient is `u^d a^{(d)}`, and its
linear coefficient is `u a^{(1)}` plus a value that depends only on `a^{(2)}, …, a^{(d)}`
(for the fixed `z`, `u`). -/
theorem lemma_3_6 (p : ℕ) [Fact p.Prime] (n d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (a : ℕ → (Fin n → ZMod p)) (z u : ZMod p) :
    let g : (ℕ → (Fin n → ZMod p)) → ZMod p → (Fin n → ZMod p) :=
      fun a x => ∑ j ∈ Finset.Icc 1 d, binom x j • a j
    let c : (ℕ → (Fin n → ZMod p)) → ℕ → (Fin n → ZMod p) :=
      fun a => binomCoeff (fun t => g a (z + t * u) - g a z)
    (∀ t : ZMod p, g a (z + t * u) - g a z = ∑ j ∈ Finset.Icc 1 d, binom t j • c a j) ∧
    c a d = u ^ d • a d ∧
    (∀ a' : ℕ → (Fin n → ZMod p), (∀ j, 2 ≤ j → j ≤ d → a' j = a j) →
        c a' 1 - u • a' 1 = c a 1 - u • a 1) := by sorry

end SmoothVDCP
