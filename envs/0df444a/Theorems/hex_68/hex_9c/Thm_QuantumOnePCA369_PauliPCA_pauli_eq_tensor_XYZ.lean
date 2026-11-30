-- Prove2me | Theorems.hex_68.hex_9c.Thm_QuantumOnePCA369_PauliPCA_pauli_eq_tensor_XYZ
-- name    : QuantumOnePCA369.PauliPCA.pauli_eq_tensor_XYZ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:18:39.240074+00:00
-- url     : https://prove2.me/theorems/689c33b3-8539-5234-b996-98434b0e7c3f
-- title:
--   $\sigma_{x,z}=\bigotimes_j\tau_{x_j,z_j}$ with $\tau\in\{I,X,Y,Z\}$
-- statement:
--   For $x,z\in\mathbb F_2^n$ let $\sigma_{x,z}=i^{x\cdot z}\bigotimes_{j=1}^nX^{x_j}Z^{z_j}$, with the dot product $x\cdot z$ taken as an integer mod 4. Then
--
--   $$\sigma_{x,z}=\bigotimes_{j=1}^n\tau_{x_j,z_j},\qquad \tau_{0,0}=I,\quad\tau_{1,0}=X,\quad\tau_{0,1}=Z,\quad\tau_{1,1}=Y,$$
--
--   with $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Y=\begin{pmatrix}0&-i\\i&0\end{pmatrix}$, $Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$.
--
--   This justifies the word "alternatively" on p. 6. The $\mathbb F_2$-parameterization $(x,z)\mapsto\sigma_{x,z}$ used throughout Sections 3–4 runs over exactly the $4^n$ $n$-site Pauli matrices, tensor products of $I,X,Y,Z$, with no extra phases. In particular, each $\sigma_{x,z}$ with all $(x_j,z_j)\ne(0,0)$ is a tensor product of non-identity single-qubit Paulis. It can therefore be measured qubit-wise with the product projections $\bigotimes_j\tfrac12(I+(-1)^{y_j}\tau_{x_j,z_j})$.
--
--   **Formalization Note** `pauli x z` is the platform definition $i^{x\cdot z}\cdot$`tensorQ`$(X^{x_j}Z^{z_j})$, and `tensorQ M` is the matrix with entries $\prod_jM_j(a_j,b_j)$. The single-qubit matrices `pauliX`, `pauliY`, `pauliZ` are those printed on p. 6.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §2 Preliminaries, p. 6: "The $n$-site Pauli matrices consist of all $n$-fold tensor products of $X,Y,Z,I$. $X=\begin{pmatrix}&1\\1&\end{pmatrix}$, $Y=\begin{pmatrix}&-i\\i&\end{pmatrix}$, $Z=\begin{pmatrix}1&\\&-1\end{pmatrix}$ ... We may alternatively parameterize the Pauli matrices by $\sigma_{x,z}:=i^{x\cdot z}\bigotimes_{j=1}^nX^{x_j}Z^{z_j}$, $x,z\in\mathbb F_2^n$. Here, in the exponent of $i$, the dot product $x\cdot z$ is taken in $\mathbb C^n$ (or mod 4)."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_eq_tensor_XYZ :
    ∀ {n : ℕ} (x z : Bits n), pauli x z = tensorQ (fun j => if x j = 0 then (if z j = 0 then 1 else pauliZ) else (if z j = 0 then pauliX else pauliY)) := by sorry

end QuantumOnePCA369.PauliPCA
