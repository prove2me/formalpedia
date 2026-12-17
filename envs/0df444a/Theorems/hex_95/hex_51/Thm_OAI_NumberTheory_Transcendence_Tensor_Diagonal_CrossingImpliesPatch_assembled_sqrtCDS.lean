-- Prove2me | Theorems.hex_95.hex_51.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_CrossingImpliesPatch_assembled_sqrtCDS
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled_sqrtCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:36.482479+00:00
-- url     : https://prove2.me/theorems/9551e73d-5c4f-51b2-9c80-233e7cfdeace
-- title:
--   A modular crossing rule implies exact expansion into disk patches
-- statement:
--   Assume the modular crossing rule for two wires. For every vertex bound $K$ there is an integer $M>0$ such that for integers $L,H>2M$ and all sufficiently large widths $w$, every width-$w$ patch with at most $K$ vertices and $s>0$ ordered distinct exposed legs has an exact dyadic expansion into connected disk patches on the same ordered legs.
--
--   $$
--   \begin{gathered}
--   Z(x)=\sum_{i=1}^{c}2^{e_i}Z_i(x),\qquad c\le 2^{2w},\\
--   |V_i|\le 3s,\qquad -Lw\le e_i\le (H+M)w .
--   \end{gathered}
--   $$
--
--   Here $Z$ is the signed partition function at boundary data $x$, $Z_i$ is the corresponding function of a disk patch, and $e_i$ is an integer. A local rule of width $w$ has at most $2^w$ states, signed unit or zero weights, and $w$-bit messages. The new widths are at most $1000(K+1)w$ and at most $1000w$ whenever $(M-L)w<e_i<Hw$.
--
--   Exact equality allows successive replacements inside a larger contraction without accumulating a fresh local error at each step.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L90-L92 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_53.hex_64.Def_SqrtCDS_Grammar

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled_sqrtCDS :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch := by sorry
