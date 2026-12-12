-- Prove2me | Theorems.hex_68.hex_d8.Thm_SmoothVDCP_lemma_4_9
-- name    : SmoothVDCP.lemma_4_9
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:47:15.803671+00:00
-- url     : https://prove2.me/theorems/68d8e67e-5332-56f7-8de1-194ee4229dbb
-- title:
--   Lemma 4.9 — lower coefficients remain i.i.d. uniform after degree reduction
-- statement:
--   Let $p$ be a prime and $1\le d<p$. Fix the top coefficients $\mathbf a_1^{(d)},\dots,\mathbf a_\ell^{(d)}\in\mathbb F_p^r$, a nonzero $\mathbf u\in\mathbb F_p^\ell$ with $\sum_i u_i^{\,d}\mathbf a_i^{(d)}=\mathbf 0$, and $\mathbf z\in\mathbb F_p^\ell$. Let the lower coefficients $\mathbf a_i^{(j)}$ ($1\le i\le\ell$, $1\le j\le d-1$) be independent and uniform in $\mathbb F_p^r$, and consider
--   $$G(t)=\sum_{i=1}^{\ell}\sum_{j=1}^{d}\left(\binom{z_i+tu_i}{j}-\binom{z_i}{j}\right)\mathbf a_i^{(j)}\qquad(t\in\mathbb F_p),$$
--   the combined label modulo $A$ in coordinates. Then its binomial-basis coefficients $\mathbf b^{(1)},\dots,\mathbf b^{(d-1)}$ are independent and uniform in $\mathbb F_p^r$.
--
--   Fixing the top coefficients, the coins that choose $\mathbf u$, and the measured representative $\mathbf z$ is the conditioning in the source. Together with Lemma 4.8 this shows each degree pass returns samples of the same shape, one degree lower.
--
--   **Formalization Note** The output coefficients are the finite-difference coefficients $\mathbf b^{(k)}=\sum_{t=0}^{k}(-1)^{k-t}\binom{k}{t}G(t)$, which are the binomial-basis coefficients by Lemma 3.5. The conclusion is an equality of distributions on $(\mathbb F_p^r)^{d-1}$. For $d=1$ it is vacuous.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.3, Lemma 4.9

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

/-- **Lemma 4.9**, arXiv:2611.18857v1, §4.3. In the setting of Lemma 4.8 (in coordinates
`𝔽_p^r`), fix the degree-`d` coefficients `a_i^{(d)}`, a nonzero `u` with
`∑_i u_i^d a_i^{(d)} = 0`, and the coset representative `z`. If the lower coefficients
`a_i^{(j)}` (`i ≤ ℓ`, `1 ≤ j ≤ d-1`) are independent and uniform in `𝔽_p^r`, then the output
coefficients `b^{(1)}, …, b^{(d-1)}` of `t ↦ ∑_i ∑_{j=1}^{d} (\binom{z_i + t u_i}{j} - \binom{z_i}{j}) a_i^{(j)}`
are independent and uniform in `𝔽_p^r`. -/
theorem lemma_4_9 (p : ℕ) [Fact p.Prime] (r ℓ d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (top : Fin ℓ → Fin r → ZMod p) (u z : Fin ℓ → ZMod p) (hu : u ≠ 0)
    (h6 : ∑ i, (u i) ^ d • top i = 0) :
    let coeff : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → Fin ℓ → ℕ → Fin r → ZMod p :=
      fun low i j => if h : 1 ≤ j ∧ j < d then low i ⟨j - 1, by omega⟩ else if j = d then top i else 0
    let G : (Fin ℓ → Fin (d - 1) → Fin r → ZMod p) → ZMod p → Fin r → ZMod p :=
      fun low t => ∑ i, ∑ j ∈ Finset.Icc 1 d, (binom (z i + t * u i) j - binom (z i) j) • coeff low i j
    PMF.map (fun low => fun k : Fin (d - 1) => binomCoeff (G low) (k.val + 1))
        (PMF.uniformOfFintype (Fin ℓ → Fin (d - 1) → Fin r → ZMod p)) =
      PMF.uniformOfFintype (Fin (d - 1) → Fin r → ZMod p) := by sorry

end SmoothVDCP
