-- Prove2me | Theorems.hex_4c.hex_91.Thm_HadamardTransform_sum_sign_dotBits
-- name    : HadamardTransform.sum_sign_dotBits
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:43:58.39363+00:00
-- url     : https://prove2.me/theorems/4c915499-0a85-53c7-91ec-af1e7d09c2bd
-- title:
--   Character orthogonality on the Boolean cube
-- statement:
--   **Character orthogonality on the Boolean cube.** For a bit string $m \in \{0,1\}^n$,
--
--   $$\sum_{i \in \{0,1\}^n} (-1)^{\,i \cdot m} \;=\; \begin{cases} 2^n & m = 0,\\ 0 & m \neq 0,\end{cases}$$
--
--   where $i \cdot m = \bigoplus_k (i_k \wedge m_k)$ is the mod-2 inner product.
--
--   This is the orthogonality relation for the characters of $(\mathbb{Z}/2)^n$. It is the identity that
--   makes the Hadamard transform unitary, and it is the workhorse of every Fourier-analytic argument on
--   the Boolean cube, from Deutsch–Jozsa and Simon's algorithm to the Fourier sampling step of phase
--   estimation.
--
--   **Formalization Note** Bit strings are `Qubits n = Fin n → Bool`, the inner product is
--   `QAlgorithms.dotBits`, and $(-1)^{i\cdot m}$ is written as the `if`-expression it unfolds to. The
--   zero string is the constant function `fun _ => false`.
-- source:
--   Derived statements, proved here. Basic properties of the n-fold Hadamard transform of the definitions library, for which no theorems existed: character orthogonality on the Boolean cube, and that the transform is an involution, Hermitian and unitary. Needed wherever an X-basis measurement is expressed as a computational-basis measurement of the Hadamard-conjugated state, as in de Wolf p.26 (2.1) and Childs p.133 (26.2).

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates

open QAlgorithms

open scoped Matrix

namespace HadamardTransform

theorem sum_sign_dotBits (n : ℕ) (m : Qubits n) :
    ∑ i : Qubits n, (if dotBits i m then (-1 : ℂ) else 1)
      = if m = (fun _ => false) then (2 ^ n : ℂ) else 0 := by sorry

end HadamardTransform
