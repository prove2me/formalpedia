-- Prove2me | Theorems.hex_64.hex_8d.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchImpliesCompression_assembled_sqrtCDS
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled_sqrtCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:15.873283+00:00
-- url     : https://prove2.me/theorems/648d151f-7bc3-5d3e-ac3e-f1e821106b0a
-- title:
--   Exact disk patch expansions imply uniform compression of disk partition functions
-- statement:
--   Assume the exact patch expansion rule. For integers $p,z\ge0$ and $t\ge100$, at all sufficiently large admissible scales, every library of signed disk maps with positive numbers of binary terminals, at most $B(p)$ vertices and width at most $B(t)$ admits one compressed representation valid for all allowed tuples, terminal inputs and nonpositive dyadic exponents.
--
--   $$
--   \begin{gathered}
--   M=NB(z),\qquad \sum_i b_{a_i}\le M,\qquad j\in\mathbb Z,\quad j\le0,\\
--   \exists q\in\mathbb Z,\qquad
--   \left|2^j\prod_i Z_{a_i}(x_i)-C(a,x,j)-2q\right|
--   \le 2^{-MB(1)} .
--   \end{gathered}
--   $$
--
--   For the integer scale $T$, write $B(i)=2^{iT}$, $N=2^{B(10^6)}$, $P=10^{1000}$ and $G=10^{900}$. The scale is admissible if some integer $h$ satisfies $10^{5000}\le h<T$ and $T^h<2^T$. A finite tuple selects maps $a_i$ with $b_{a_i}$ terminals, input strings $x_i$ and partition values $Z_{a_i}(x_i)$. The compressed value $C$ sums over compatible records. Each map has at most $2^{B(t+100)}$ records and as many possible keys, with charges bounded in magnitude by $2^{B(1)}$. The common acceptance test uses at most $B(1)$ cost coordinates with slopes of magnitude at most one and limits of magnitude at most $N^2$. Every accepted configuration has at most $MB(1)$ rows and exponent in $[-N^2,0]$.
--
--   Uniformity over the terminal inputs and the external exponent permits use inside a larger weighted sum.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L115-L121 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_53.hex_64.Def_SqrtCDS_Grammar

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled_sqrtCDS :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression := by sorry
