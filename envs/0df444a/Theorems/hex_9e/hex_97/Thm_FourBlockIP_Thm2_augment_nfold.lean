-- Prove2me | Theorems.hex_9e.hex_97.Thm_FourBlockIP_Thm2_augment_nfold
-- name    : FourBlockIP.Thm2.augment_nfold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:33.237899+00:00
-- url     : https://prove2.me/theorems/9e973a88-d91f-5f15-9d2c-6365a27125a9
-- title:
--   $[A,\ I]$ is an $n$-fold matrix after permuting columns (Koutecký–Lassota–Ligthart, proof of Theorem 2)
-- statement:
--   Let a 4-block integer program be given with $n\ge1$ blocks, global blocks $B_i\in\{-\Delta,\dots,\Delta\}^{r\times t}$ and local blocks $D_i\in\{-\Delta,\dots,\Delta\}^{s\times t}$, and let
--
--   $$A=\begin{pmatrix}B_1&B_2&\cdots&B_n\\ D_1&&&\\ &D_2&&\\ &&\ddots&\\ &&&D_n\end{pmatrix}\in\mathbb Z^{(r+ns)\times nt}$$
--
--   be the matrix used in the proof of Theorem 2. Then the columns of the augmented matrix $[A,\ I_{r+ns}]$ can be permuted so that the result is an $n$-fold matrix with $r$ linking rows, $s$ local rows per block and entries bounded by $\max(\Delta,1)$:
--
--   $$[A,\ I]\,P_\sigma\in n\text{-fold}(r,s,\max(\Delta,1))\quad\text{for some column permutation }\sigma .$$
--
--   The identity columns of the local rows of block $i$ join the $i$-th brick, and the identity columns of the $r$ global rows join one of the bricks. This is what allows the $n$-fold machinery (the IDP dilation of Lemma 5 and $n$-fold IP algorithms) to be applied to the augmented system $[A,I]$ appearing in the framework of Lemma 7.
--
--   **Formalization Note** $A$ is `fwA I` from the definition file `FourBlockIP_Thm2_FrameworkInstance`. Rows are global rows first, then the local rows of each block in order, and columns are ordered block by block. The membership is in the platform class `nfold`, which fixes the row and column layout exactly; the bricks may have different widths. The hypothesis $n\ge1$ is needed: for $n=0$ and $r,s>0$ the $r$ global identity columns cannot be placed in any brick. The bound $\max(\Delta,1)$ accounts for the identity entries when $\Delta=0$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 9, proof of Theorem 2: 'Note that [A, I] ∈ n-fold(r, s, Δ) (after permuting columns).' Here A = [B_1 ⋯ B_n; D_1, …, D_n] is the n-fold part of the 4-block matrix.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
import Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance

namespace FourBlockIP.Thm2

open FourBlockIP.FPT

theorem augment_nfold (I : Instance) (hn : 1 ≤ I.n) :
    ∃ σ : Equiv.Perm (Fin (I.n * I.t + (I.r + I.n * I.s))),
      (⟨I.r + I.n * I.s, I.n * I.t + (I.r + I.n * I.s), (augment (fwA I)).submatrix id σ⟩ :
        SizedMatrix) ∈ nfold I.r I.s (max I.delta 1) := by sorry

end FourBlockIP.Thm2
