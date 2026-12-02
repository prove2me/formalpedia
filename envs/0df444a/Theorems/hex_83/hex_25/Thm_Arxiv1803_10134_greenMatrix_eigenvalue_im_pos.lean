-- Prove2me | Theorems.hex_83.hex_25.Thm_Arxiv1803_10134_greenMatrix_eigenvalue_im_pos
-- name    : Arxiv1803_10134.greenMatrix_eigenvalue_im_pos
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-01T20:21:43.066944+00:00
-- url     : https://prove2.me/theorems/8325daf2-234d-585b-bdfc-465c399f853c
-- title:
--   Strict positivity of imaginary parts of elastic Green's matrix eigenvalues
-- statement:
--   Let $\hat{G}(\omega_0) \in \mathbb{C}^{3N \times 3N}$ be the elastic Green's matrix at frequency $\omega_0 > 0$ for $N$ distinct point scatterers at positions $r_1, \dots, r_N \in \mathbb{R}^3$ in a homogeneous isotropic medium with mass density $\rho_0 > 0$ and compressive and shear wave speeds $c_p, c_s > 0$. Then every eigenvalue $\Lambda \in \mathbb{C}$ of $\hat{G}(\omega_0)$ (with a nonzero eigenvector $v \in \mathbb{C}^{3N}$) satisfies
--
--   $$\operatorname{Im} \Lambda > 0.$$
--
--   Equivalently, the real symmetric matrix $\operatorname{Im}\hat{G}(\omega_0)$ is strictly positive definite, guaranteeing that every quasi-mode decay rate $\Gamma_n = \Gamma_0 \operatorname{Im}\Lambda_n$ is strictly positive.
-- source:
--   Skipetrov and Beltukov, Anderson transition for elastic waves in three dimensions, arXiv:1803.10134v3 (2018), Section III A, eqs. (12)-(13) and (17)-(18), PDF pp. 4-5 (auxiliary lemma for decaying quasi-modes)

import Mathlib
import Definitions.hex_eb.hex_de.Def_Arxiv1803_10134_Basic

open Complex MeasureTheory Filter Topology

namespace Arxiv1803_10134

theorem greenMatrix_eigenvalue_im_pos {N : ℕ} (rho0 cp cs om0 : ℝ) (hrho0 : 0 < rho0)
    (hcp : 0 < cp) (hcs : 0 < cs) (hom0 : 0 < om0)
    (r : Fin N → Space) (hr : Function.Injective r)
    (lam : ℂ) (v : Idx N → ℂ) (hv : v ≠ 0)
    (heig : (greenMatrix rho0 cp cs om0 r).mulVec v = lam • v) :
    0 < lam.im := by sorry

end Arxiv1803_10134
