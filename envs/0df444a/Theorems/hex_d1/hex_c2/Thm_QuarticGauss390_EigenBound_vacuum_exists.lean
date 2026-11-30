-- Prove2me | Theorems.hex_d1.hex_c2.Thm_QuarticGauss390_EigenBound_vacuum_exists
-- name    : QuarticGauss390.EigenBound.vacuum_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:03:33.274277+00:00
-- url     : https://prove2.me/theorems/d1c29e36-8376-4bd4-97f4-f5eca3485b71
-- title:
--   Existence of the vacuum of a rotated CAR frame
-- statement:
--   **Existence of the rotated vacuum.** Let $c_0,\dots,c_{2n-1}$ be Hermitian matrices on the $2^n$-dimensional space $\mathcal H=\mathbb C^{\{0,1\}^n}$ satisfying the canonical anticommutation relations $c_ic_j+c_jc_i=2\delta_{ij}I$. Let $O$ be any real orthogonal $2n\times 2n$ matrix (either determinant), and put $\tilde c_a=\sum_i O_{ai}c_i$ and $\tilde a_j=\tfrac12(\tilde c_{2j}+i\,\tilde c_{2j+1})$ for $j=0,\dots,n-1$. Then there is a unit vector $|g\rangle\in\mathcal H$ with
--
--   $$\tilde a_j\,|g\rangle=0\qquad\text{for all } j .$$
--
--   In other words, every choice of real orthogonal frame has a common vacuum, so the pure Gaussian state of Definition 2.4 associated with $O$ exists. This is the existence half of the standard fact that a CAR system in dimension $2^n$ has a (unique up to phase) vacuum; it underlies the statements of Section 2.3 that Gaussian states and the Fock basis exist.
--
--   **Formalization Note** Majoranas are $0$-indexed; the paper's pair $(2j-1,2j)$ is $(2j,2j+1)$ here, matching `rotAnnihilation`.
-- source:
--   Parekh, Improved classical optimization of fermionic Hamiltonians beyond Gaussian states, STOC 2027 submission #390, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/390.pdf, p.8, Definition 2.4 and Section 2.3

import Mathlib
import Definitions.hex_e4.hex_8a.Def_QuarticGauss390_EigenBound_CAR
import Definitions.hex_f5.hex_a3.Def_QuarticGauss390_EigenBound_Gaussian

open Matrix

namespace QuarticGauss390.EigenBound

theorem vacuum_exists {n : ℕ} (C : CAR n) (O : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hO : O ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ) :
    ∃ g : Vec n, IsState g ∧ ∀ j : Fin n, rotAnnihilation C O j *ᵥ g = 0 := by sorry

end QuarticGauss390.EigenBound
