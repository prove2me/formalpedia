-- Prove2me | Theorems.hex_59.hex_a9.Thm_SmoothVDCP_lemma_4_6
-- name    : SmoothVDCP.lemma_4_6
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:46:32.374846+00:00
-- url     : https://prove2.me/theorems/59a9c7ec-f9b8-59a9-a8b0-ad0b7b48ac30
-- title:
--   Lemma 4.6 — combined labels stay uniform
-- statement:
--   Let $p$ be a prime, $L$ a finite abelian group, $\mathbf u\in\mathbb F_p^\ell$ nonzero and $\mathbf z\in\mathbb F_p^\ell$. If $f_1,\dots,f_\ell:\mathbb F_p\to L$ are independent uniformly random functions with $f_i(0)=0$, then
--   $$g(t)=\sum_{i=1}^{\ell}\bigl(f_i(z_i+tu_i)-f_i(z_i)\bigr)$$
--   is a uniformly random function $\mathbb F_p\to L$ with $g(0)=0$.
--
--   Since the measured coset is independent of the labels (Lemma 4.5), fixing $\mathbf u$ and $\mathbf z$ is the same as conditioning on them; so this is the "even conditioned on $\mathbf u$ and $\mathbf z$" form of the lemma.
--
--   **Formalization Note** The source takes labels in $\widehat H$; the Lean statement allows any finite abelian group $L$, which is equivalent because every finite abelian group is the dual of a finite abelian group. The conclusion is an equality of distributions: the push-forward of the uniform distribution under $(f_i)\mapsto g$ is uniform.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.2, Lemma 4.6

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

/-- **Lemma 4.6**, arXiv:2611.18857v1, §4.2. Let `L` be a finite abelian group (the label group
`Ĥ`), `u ∈ 𝔽_p^ℓ` nonzero and `z ∈ 𝔽_p^ℓ` fixed. If `f_1, …, f_ℓ : 𝔽_p → L` are independent
uniformly random functions vanishing at `0`, then the combined label
`g(t) = ∑_i (f_i(z_i + t u_i) - f_i(z_i))` is a uniformly random function vanishing at `0`. -/
theorem lemma_4_6 (p : ℕ) [Fact p.Prime] (L : Type*) [AddCommGroup L] [Fintype L] [DecidableEq L]
    (ℓ : ℕ) (u : Fin ℓ → ZMod p) (hu : u ≠ 0) (z : Fin ℓ → ZMod p) :
    PMF.map (fun f : Fin ℓ → Vanishing p L => combine (fun i => (f i).1) u z)
        (PMF.uniformOfFintype _) = PMF.uniformOfFintype (Vanishing p L) := by sorry

end SmoothVDCP
