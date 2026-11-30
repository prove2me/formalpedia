-- Prove2me | Theorems.hex_8f.hex_4b.Thm_ExplicitTensorBarrier694_Explicit_blockTensor_aConcise
-- name    : ExplicitTensorBarrier694.Explicit.blockTensor_aConcise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:16.735744+00:00
-- url     : https://prove2.me/theorems/8f4b9776-37b0-57eb-abf6-651bb0cde5f5
-- title:
--   The block tensor $T_{e,m}$ is $A$-concise
-- statement:
--   Let $e\ge2$ and $m\ge e^2$ be integers and let $T_{e,m}\in A\otimes B\otimes C$ be the tensor of equation (3.2) of the source, with
--
--   $$(T_{e,m})_{(i,\alpha),(j,u),(k,v)}=\begin{cases}2^{\alpha(j+u+v)},&k=i+j,\\0,&k\ne i+j,\end{cases}$$
--
--   for $0\le i<m$, $0\le\alpha<e^2$, $0\le j,k<me$, $0\le u,v<e$. Then $T_{e,m}$ is $A$-concise: its contraction map $A^*\to B\otimes C$, $\varphi\mapsto\sum_a\varphi(a)\,T_{a,\cdot,\cdot}$, is injective.
--
--   Conciseness is the hypothesis needed to apply the border substitution method (Lemma 2.4) to $T_{e,m}$ in the proof of Theorem 3.5.
--
--   **Formalization Note** The tensor is `blockTensor e m`, with mixed-radix coordinates $a=ie^2+\alpha$, $b=je+u$, $c=ke+v$.
-- source:
--   Lovitz, Explicit tensors beyond the linear flattening barrier, STOC 2027 submission #694, Section 3.1, p.9 (paragraph verifying that T_{e,m} is A-concise), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/694.pdf

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction

namespace ExplicitTensorBarrier694.Explicit

theorem blockTensor_aConcise (e m : ℕ) (he : 2 ≤ e) (hm : e ^ 2 ≤ m) :
    AConcise (blockTensor e m) := by sorry

end ExplicitTensorBarrier694.Explicit
