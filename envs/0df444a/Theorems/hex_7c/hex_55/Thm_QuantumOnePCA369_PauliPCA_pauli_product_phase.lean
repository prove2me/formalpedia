-- Prove2me | Theorems.hex_7c.hex_55.Thm_QuantumOnePCA369_PauliPCA_pauli_product_phase
-- name    : QuantumOnePCA369.PauliPCA.pauli_product_phase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:39:01.317161+00:00
-- url     : https://prove2.me/theorems/7c552eab-0c15-5fc6-9f7a-2c1813e6d7ca
-- title:
--   Pauli multiplication: $\sigma_{x,z}\sigma_{x',z'}=i^{\theta}\sigma_{x+x',z+z'}$
-- statement:
--   For all $x,z,x',z'\in\mathbb F_2^n$, the product of two Pauli matrices is, up to a power of $i$, the Pauli matrix indexed by the sum in phase space:
--
--   $$\sigma_{x,z}\,\sigma_{x',z'}=i^{\,\theta}\,\sigma_{x+x',\,z+z'},\qquad \theta=x\cdot z+x'\cdot z'-(x+x')\cdot(z+z')+2\,(z\cdot x')\pmod 4,$$
--
--   where all dot products are integer dot products of $0/1$ vectors read mod $4$.
--
--   So $\{i^k\sigma_{x,z}\}$ is a group, and $(x,z)\mapsto\sigma_{x,z}$ is a projective representation of $\mathbb F_2^{2n}$. This is the phase-space structure behind the affine Pauli families of §1.1.1. Combined with `pauli_commutation`, it gives the full multiplication table of the Pauli matrices.
--
--   **Formalization Note** $i^\theta$ is `iPow θ` with $\theta\in\mathbb Z/4$, and the dot products are `dot4` (integer dot product mod 4) from `Def_QuantumOnePCA369_PauliPCA_Basic`. The term $2\,(z\cdot x')$ only matters mod 2, where it is the $\mathbb F_2$ dot product.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 (p. 6): "We may alternatively parameterize the Pauli matrices by $\sigma_{x,z}:=i^{x\cdot z}\bigotimes_{j=1}^nX^{x_j}Z^{z_j}$, $x,z\in\mathbb F_2^n$. Here, in the exponent of $i$, the dot product $x\cdot z$ is taken in $\mathbb C^n$ (or mod 4). In this form, one may view the Pauli matrices as signed permutations; a useful computational fact is the following. $\sigma_{x,z}|y\rangle=i^{x\cdot z}(-1)^{z\cdot y}|y+x\rangle$ (1)."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_product_phase :
    ∀ {n : ℕ} (x z x' z' : Bits n), pauli x z * pauli x' z' = iPow (dot4 x z + dot4 x' z' - dot4 (x + x') (z + z') + 2 * dot4 z x') • pauli (x + x') (z + z') := by sorry

end QuantumOnePCA369.PauliPCA
