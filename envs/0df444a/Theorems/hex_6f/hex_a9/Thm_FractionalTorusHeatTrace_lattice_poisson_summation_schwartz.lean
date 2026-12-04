-- Prove2me | Theorems.hex_6f.hex_a9.Thm_FractionalTorusHeatTrace_lattice_poisson_summation_schwartz
-- name    : FractionalTorusHeatTrace.lattice_poisson_summation_schwartz
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T09:59:14.600386+00:00
-- url     : https://prove2.me/theorems/6fa9296d-0742-508c-9985-4be4390a5b09
-- title:
--   Lattice Poisson Summation Formula for Schwartz Functions in Covolume Form
-- statement:
--   Let $d \ge 1$ be an integer, let $\Lambda \subset \mathbb{R}^d$ be a full-rank $\mathbb{Z}$-lattice with covolume $\operatorname{vol}(\mathbb{T}^d) = \operatorname{covol}(\Lambda)$ and dual lattice $\Lambda^* = \{k \in \mathbb{R}^d : \forall v \in \Lambda,\ \langle k, v \rangle \in \mathbb{Z}\}$. For every complex-valued Schwartz function $f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$, prove the dual-to-primal Poisson summation identity
--   $$\sum_{k \in \Lambda^*} f(k) = \operatorname{vol}(\mathbb{T}^d) \sum_{n \in \Lambda} \widehat{f}(n),$$
--   where $\widehat{f}(\xi) = \int_{\mathbb{R}^d} e^{-2\pi i \langle x, \xi \rangle} f(x)\,dx$ denotes Mathlib's normalized Fourier transform `𝓕 f`.
-- source:
--   Decomposition lemma 2B for Milestone 2 (classical theta Poisson identity) of FractionalTorusHeatTrace.

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open scoped FourierTransform SchwartzMap

namespace FractionalTorusHeatTrace

theorem lattice_poisson_summation_schwartz
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∑' k : dualLattice Λ, f (k : EuclideanSpace ℝ (Fin d)) =
      (torusCovolume Λ : ℂ) *
        ∑' n : Λ, 𝓕 f (n : EuclideanSpace ℝ (Fin d)) := by sorry

end FractionalTorusHeatTrace
