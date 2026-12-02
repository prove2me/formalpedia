-- Prove2me | Theorems.hex_76.hex_d8.Thm_OAI_LinearAlgebra_FiniteFourier_batchedFourierComplexity
-- name    : OAI.LinearAlgebra.FiniteFourier.batchedFourierComplexity
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-01T21:42:55.606995+00:00
-- url     : https://prove2.me/theorems/76d86307-3030-54d0-9b74-3fd5abc543be
-- title:
--   Theorems 1.1 and 1.2 — the Fourier exponent for batches of transforms, with the robust lower bound
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1** (The Fourier exponent). Let $G_1,\ldots,G_J$ be finite abelian groups of common order $N\ge2$, where $J\ge1$. Suppose $N$ is invertible in $K$ and $K$ contains a primitive root of unity of order $\exp(G_j)$ for each $j$. Let $T$ be the direct sum of their Fourier transforms, choosing the forward or inverse transform independently in each block. For an absolute $c>0$ and a constant $C_\epsilon$ depending only on $\epsilon>0$,
--   $$c\,JN\sqrt{\log N}\ \le\ C_K(T)\ \le\ C_\epsilon\,JN(1+\log N)^{1/2+\epsilon}.$$”
--
--   OpenAI, p. 2: “**Theorem 1.2** (Robust lower bound). With $T$ as in Theorem 1.1 and $h=JN$, there are absolute constants $c,\beta,\eta>0$ with the following property. Suppose $T$ belongs to the Zariski closure over $\overline K$ of all sums $M+B+Z$ satisfying
--   $$M\in\mathcal C_s(h),\qquad \operatorname{rank}B\le\beta h,\qquad |\operatorname{supp}Z|\le\eta h\,2^{\sqrt{\log N}/8}.$$
--   Then $s\ge c\,h\sqrt{\log N}$.”
--
--   The statement (`BatchedFourierComplexityTheorem` of the bundle `Def_FiniteFourierExponent`): there are constants $c,\beta,\eta>0$ such that for every $\varepsilon>0$ there is $C>0$ such that, for all $J\ge1$ and $n\ge2$, every field $K$ and every family of $J$ Fourier blocks of order $n$ over $K$, with $h=Jn$, $\ell=\sqrt{\log_2 n}$ and $T$ the block-diagonal matrix of the blocks:
--
--   1. $c\,h\,\ell\le C_K(T)\le C\,h\,(1+\log_2 n)^{1/2+\varepsilon}$, where $C_K(T)$ is the least number of binary linear gates of an acyclic circuit over $K$ computing $T$;
--   2. for every natural number $S$: if $T$ lies in the Zariski closure over $\overline K$ of all sums $M+B+Z$, where $M$ is realized by a regular feedback system over $\overline K$ with at most $S$ states, $\operatorname{rank}B\le\beta h$ and $Z$ has at most $\eta h\,2^{\ell/8}$ nonzero entries, then $c\,h\,\ell\le S$.
--
--   Each block is a finite abelian group of order $n$ with $|G|\ne0$ in $K$ and a primitive root of unity of order its exponent in $K$, with a choice of the forward transform or the normalized inverse transform.
--
--   *Formalization note.* The paper's two theorems are one Lean statement, with a single constant $c$ serving both lower bounds. The common order $N$ is written $n$. The group elements and the characters of each block are listed in arbitrary orders by the same indices $0,\ldots,n-1$, so that $T$ is a square matrix indexed by pairs (position, block). The inverse transform is the matrix with entries $|G|^{-1}\chi(-g)$. The groups lie in one type universe and the field in another. The statement does not assert separately that an admissible group of order $n$ has exactly $n$ characters: each block carries an enumeration of its characters by $0,\ldots,n-1$ as data, and a family of blocks is what the theorem quantifies over. Nor does it assert separately that some circuit computes $T$: $C_K(T)$ is an infimum in $\mathbb N$ that would be $0$ if there were none.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf, pp. 1–2, Theorems 1.1 and 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean (result families 130 and 379), Apache License 2.0

import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent

namespace OAI.LinearAlgebra.FiniteFourier

universe u v

theorem batchedFourierComplexity : BatchedFourierComplexityTheorem.{u,v} := by
  sorry

end OAI.LinearAlgebra.FiniteFourier
