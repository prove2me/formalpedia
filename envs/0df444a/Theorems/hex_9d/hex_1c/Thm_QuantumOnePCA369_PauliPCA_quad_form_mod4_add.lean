-- Prove2me | Theorems.hex_9d.hex_1c.Thm_QuantumOnePCA369_PauliPCA_quad_form_mod4_add
-- name    : QuantumOnePCA369.PauliPCA.quad_form_mod4_add
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:43:14.169986+00:00
-- url     : https://prove2.me/theorems/9d1c9643-49d6-5c53-8916-01f71e23af14
-- title:
--   $(x+y)\cdot A(x+y)\equiv x\cdot Ax+2x\cdot Ay+y\cdot Ay\pmod 4$ for symmetric $A$ (proof of Lemma 3.3)
-- statement:
--   Let $A\in\mathrm{Sym}_m(\mathbb F_2)$ be a symmetric $0/1$ matrix. For $x\in\{0,1\}^m$ write
--   $$x\cdot Ax=\sum_{i,j}x_iA_{ij}x_j\pmod 4$$
--   for the quadratic form computed with all entries lifted to $\{0,1\}\subset\mathbb Z$ and read mod 4. Then for all $x,y\in\mathbb F_2^m$, where $x+y$ is addition in $\mathbb F_2^m$,
--   $$(x+y)\cdot A(x+y)\ \equiv\ x\cdot Ax+2\,x\cdot Ay+y\cdot Ay\pmod 4,$$
--   with $x\cdot Ay=\sum_{i,j}x_iA_{ij}y_j$ computed in the same lifted way.
--
--   This is the first identity in the proof of Lemma 3.3 (correctness of Algorithm 2). It lets the phase $i^{x\cdot(A_rx+c_r)}$ of the sampled Pauli $\sigma_{x,A_rx+c_r}$ factor as $i^{(x+y)\cdot A_r(x+y)}(-i)^{y\cdot A_ry}$ times a sign. That factorization turns the projected Pauli matrices into a convolution computable by fast Walsh–Hadamard transforms.
--
--   **Formalization Note** The lifted quadratic form is the platform definition `quad4 A x`, and symmetry is `A.IsSymm`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.3 (p. 9): "To start, note that $(x+y)\cdot A_r(x+y)=x\cdot A_rx+2x\cdot A_ry+y\cdot A_ry\bmod 4$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem quad_form_mod4_add :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2)), A.IsSymm → ∀ x y : Bits m,
      quad4 A (x + y) = quad4 A x + quad4 A y +
        2 * ∑ i, ∑ j, ((x i).val * (A i j).val * (y j).val : ZMod 4) := by sorry

end QuantumOnePCA369.PauliPCA
